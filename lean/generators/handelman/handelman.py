"""Exact Handelman-type positivity certificates modulo an ideal (any number of variables).

Given H, generators g_1..g_m (>= 0 on the region) and equations e_1..e_l (= 0 on the region), find

    H = eps + sum_alpha lam_alpha * prod_k g_k^alpha_k + sum_j q_j * e_j,

lam_alpha in Q_{>=0}, eps in Q_{>0}, q_j in Q[x] free, every product of total degree <= D.
Each product is >= 0 on the region and each e_j vanishes there, so H >= eps > 0 on the region.

Method.
1. Columns (all products prod g^alpha of degree <= D, and monomial multiples of the e_j) are built as dense
   float arrays by repeated convolution (numpy), so tens of thousands of products are cheap.
2. LP (HiGHS dual simplex via highspy): minimise sum lam (on normalised columns) s.t. the identity.
3. Exact re-solve over Q (python-flint rref): first on the LP support (small rationals, like
   ../goldberg.py), else on the full simplex basis. Multipliers are checked >= 0 and the identity
   is re-verified exactly with sympy.
Lean checks the identity with `linear_combination` / `ring` and the sign with `positivity`.

`certify_mod` (the identity imposed modulo a Groebner basis, optionally rounded to a small common denominator
and repaired by `round_absorb`) found the certificates in `data/`, with earlier settings (see type4040_certs.py);
the Lean text is written by `emit_lean.py`.
Needs numpy, scipy, sympy, highspy and python-flint.
"""
import itertools
import os
import time

import flint
import highspy
import numpy as np
import scipy.sparse as sps
import sympy as sp


def monos(nv, d):
    out = []
    for tot in range(d + 1):
        for comb in itertools.combinations_with_replacement(range(nv), tot):
            e = [0] * nv
            for i in comb:
                e[i] += 1
            out.append(tuple(e))
    return out


def dense(p, vars_, D):
    arr = np.zeros((D + 1,) * len(vars_))
    for m, v in sp.Poly(p, *vars_).terms():
        arr[m] = float(v)
    return arr


def conv(A, B, D):
    """Product of dense polynomials (callers keep the total degree <= D, so nothing is truncated)."""
    out = np.zeros_like(A)
    for idx in np.argwhere(B != 0):
        sl_out = tuple(slice(int(i), D + 1) for i in idx)
        sl_in = tuple(slice(0, D + 1 - int(i)) for i in idx)
        out[sl_out] += B[tuple(idx)] * A[sl_in]
    return out


LP_SOLVER = os.environ.get('HANDELMAN_SOLVER', 'ipm')  # 'simplex' (dual) was used for c_111, b_111


def solve_lp_basis(A, f, cost, free_mask):
    """min cost.x s.t. A x = f, x >= 0 except free columns. Returns (x, basic_cols) or (None, status)."""
    m, n = A.shape
    A = sps.csc_matrix(A)
    h = highspy.Highs()
    h.silent()
    if LP_SOLVER == 'ipm':
        # interior point + crossover (a vertex): the columns are dense, so A D A^T (m x m, m = number of
        # monomials) is cheap, while dual simplex pricing over tens of thousands of dense columns is slow
        h.setOptionValue('solver', 'ipm')
        h.setOptionValue('run_crossover', 'on')
    else:
        h.setOptionValue('solver', 'simplex')
        h.setOptionValue('simplex_strategy', 1)  # dual
    h.setOptionValue('threads', 1)
    lp = highspy.HighsLp()
    lp.num_col_ = n
    lp.num_row_ = m
    inf = highspy.kHighsInf
    lp.col_cost_ = np.asarray(cost, dtype=float)
    lp.col_lower_ = np.where(free_mask, -inf, 0.0)
    lp.col_upper_ = np.full(n, inf)
    lp.row_lower_ = np.asarray(f, dtype=float)
    lp.row_upper_ = np.asarray(f, dtype=float)
    lp.a_matrix_.format_ = highspy.MatrixFormat.kColwise
    lp.a_matrix_.start_ = A.indptr
    lp.a_matrix_.index_ = A.indices
    lp.a_matrix_.value_ = A.data
    h.passModel(lp)
    h.run()
    st = h.getModelStatus()
    if st != highspy.HighsModelStatus.kOptimal:
        return None, h.modelStatusToString(st)
    sol = h.getSolution()
    basis = h.getBasis()
    kb = highspy.HighsBasisStatus.kBasic
    bcols = [j for j in range(n) if basis.col_status[j] == kb]
    return np.array(sol.col_value), bcols


def certify(H, gens, eqs, vars_, D, eps=sp.Rational(1, 10**4), eq_deg=None, verbose=True,
            max_products=400000):
    """gens: sympy exprs (>= 0 on the region); eqs: sympy exprs (= 0 on the region). Returns dict or None."""
    t0 = time.time()
    nv = len(vars_)
    gd = [dense(g, vars_, D) for g in gens]
    gdeg = [max(1, sp.Poly(g, *vars_).total_degree()) for g in gens]
    mon = monos(nv, D)
    midx = {m: i for i, m in enumerate(mon)}
    flat_idx = np.full((D + 1,) * nv, -1, dtype=np.int64)
    for m, i in midx.items():
        flat_idx[m] = i
    prods, rows, cols, vals = [], [], [], []

    def add_col(arr, label):
        j = len(prods)
        prods.append(label)
        nz = np.nonzero(arr)
        fi = flat_idx[nz]
        assert (fi >= 0).all()
        rows.extend(fi.tolist()); cols.extend([j] * len(fi)); vals.extend(arr[nz].tolist())

    one = np.zeros((D + 1,) * nv); one[(0,) * nv] = 1.0

    def rec(i, arr, d, label):
        if len(prods) > max_products:
            raise RuntimeError("too many products")
        if i == len(gens):
            add_col(arr, tuple(label)); return
        k = 0
        cur = arr
        while d + k * gdeg[i] <= D:
            rec(i + 1, cur, d + k * gdeg[i], label + [k])
            k += 1
            if d + k * gdeg[i] <= D:
                cur = conv(cur, gd[i], D)
    rec(0, one, 0, [])
    nP = len(prods)
    for j, e in enumerate(eqs):
        ed = dense(e, vars_, D)
        de = sp.Poly(e, *vars_).total_degree()
        for m in monos(nv, (D if eq_deg is None else eq_deg) - de):
            arr = np.zeros((D + 1,) * nv)
            sl_out = tuple(slice(mi, D + 1) for mi in m)
            sl_in = tuple(slice(0, D + 1 - mi) for mi in m)
            arr[sl_out] = ed[sl_in]
            add_col(arr, ('q', j, m))
    nQ = len(prods) - nP
    Hp = sp.Poly(sp.expand(H), *vars_)
    if Hp.total_degree() > D:
        raise ValueError("deg H > D")
    tgt = {m: sp.Rational(v) for m, v in Hp.terms()}
    tgt[(0,) * nv] = tgt.get((0,) * nv, 0) - eps
    f = np.zeros(len(mon))
    for m, v in tgt.items():
        f[midx[m]] = float(v)
    A = sps.csc_matrix((vals, (rows, cols)), shape=(len(mon), nP + nQ))
    nrm = np.sqrt(np.asarray(A.multiply(A).sum(axis=0))).ravel()
    nrm[nrm == 0] = 1
    As = A @ sps.diags(1 / nrm)
    cost = np.concatenate([np.ones(nP), np.zeros(nQ)])
    free = np.concatenate([np.zeros(nP, bool), np.ones(nQ, bool)])
    if verbose:
        print(f"  LP {len(mon)} rows x {nP}+{nQ} cols (D={D}), built {time.time()-t0:.1f}s", flush=True)
    x, bcols = solve_lp_basis(As, f, cost, free)
    if x is None:
        if verbose:
            print("  LP status:", bcols, f"({time.time()-t0:.1f}s)", flush=True)
        return None
    if verbose:
        print(f"  LP solved {time.time()-t0:.1f}s; basic cols {len(bcols)}", flush=True)

    gp = [sp.Poly(g, *vars_) for g in gens]
    eqp = [sp.Poly(e, *vars_) for e in eqs]
    pcache = {}

    def exact_poly(j):
        if j < nP:
            p = sp.Poly(1, *vars_)
            for k, e in enumerate(prods[j]):
                if e:
                    p = p * gp[k] ** e
        else:
            _, jj, m = prods[j]
            p = sp.Poly(sp.Mul(*[v**e for v, e in zip(vars_, m)]), *vars_) * eqp[jj]
        return p

    def exact_col(j):
        if j not in pcache:
            pcache[j] = dict(exact_poly(j).terms())
        return pcache[j]

    def fq(v):
        q_ = sp.Rational(v)
        return flint.fmpq(int(q_.p), int(q_.q))

    def solve_on(colset):
        ecols = [exact_col(j) for j in colset]
        rws = sorted({midx[mono] for ec in ecols for mono in ec} | {midx[m] for m in tgt})
        rk = {i: k for k, i in enumerate(rws)}
        Maug = flint.fmpq_mat(len(rws), len(colset) + 1)
        for jj, ec in enumerate(ecols):
            for mono, v in ec.items():
                Maug[rk[midx[mono]], jj] = fq(v)
        for mono, v in tgt.items():
            Maug[rk[midx[mono]], len(colset)] = fq(v)
        R, rank = Maug.rref()
        sol_ = {}
        for r in range(rank):
            piv = next(cc for cc in range(len(colset) + 1) if R[r, cc] != 0)
            if piv == len(colset):
                return None
            sol_[colset[piv]] = R[r, len(colset)]
        return sol_

    vals_ = None
    supp = [j for j in range(nP) if x[j] > 1e-12] + list(range(nP, nP + nQ))
    if len(supp) <= 2000:
        vals_ = solve_on(supp)
        if vals_ is not None and any(vals_[j] < 0 for j in vals_ if j < nP):
            vals_ = None
        if verbose:
            print(f"  support ({len(supp)} cols) re-solve:", "ok" if vals_ is not None else "failed",
                  flush=True)
    if vals_ is None:
        vals_ = solve_on(bcols)
        if vals_ is None:
            if verbose:
                print("  exact basis solve failed", flush=True)
            return None
    lam, q = {}, [0] * len(eqs)
    tot = sp.Poly(eps, *vars_)
    for j, v in vals_.items():
        if v == 0:
            continue
        vr = sp.Rational(int(v.p), int(v.q))
        if j < nP:
            if vr < 0:
                if verbose:
                    print(f"  exact solution has a negative multiplier {float(vr):.3g}", flush=True)
                return None
            lam[prods[j]] = vr
        else:
            _, jj, m = prods[j]
            q[jj] += vr * sp.Mul(*[v_**e for v_, e in zip(vars_, m)])
        tot += vr * exact_poly(j)
    if not (tot - Hp).is_zero:
        if verbose:
            print("  identity check FAILED", flush=True)
        return None
    if verbose:
        qt = sum(len(sp.Poly(qq, *vars_).terms()) for qq in q if qq != 0)
        maxden = max([sp.Rational(v).q for v in lam.values()] + [1])
        print(f"  exact certificate: {len(lam)} products, {qt} ideal terms, eps={eps}, max denominator "
              f"{maxden}, verified ({time.time()-t0:.1f}s)", flush=True)
    return dict(lam=lam, q=[sp.expand(qq) for qq in q], eps=eps, D=D)


def nf_matrix(G, vars_, D, order='grevlex'):
    """Normal forms of all monomials of degree <= D modulo the Groebner basis G (sympy).
    Returns (mon, nmon, NF) with NF a dict-of-dicts: NF[i] = {j: coeff} mapping monomial i to normal monomials j."""
    nv = len(vars_)
    mon = monos(nv, D)
    nfs = []
    for m in mon:
        e = sp.Mul(*[v**k for v, k in zip(vars_, m)])
        _, r = sp.reduced(e, G, *vars_, order=order)
        nfs.append(dict(sp.Poly(r, *vars_).terms()) if r != 0 else {})
    nmon = sorted({k for d in nfs for k in d})
    nidx = {k: j for j, k in enumerate(nmon)}
    NF = [{nidx[k]: sp.Rational(v) for k, v in d.items()} for d in nfs]
    return mon, nmon, NF


def certify_mod(H, gens, Gb, vars_, D, eps=sp.Rational(1, 10**4), verbose=True, order='grevlex',
                max_products=400000, rounding=None, den=10**6, lp_exclude=(), phase2=None):
    """Like certify with eqs = generators of an ideal, but the identity is imposed in the quotient ring:
    every column is replaced by its normal form modulo the Groebner basis Gb (no free multipliers).
    The vertex solution then has few, small rationals. The ideal cofactor is recovered by division.
    Returns dict(lam, eps, D, cof=[...]) with H - eps - sum lam prod g = sum cof_j * Gb_j."""
    t0 = time.time()
    nv = len(vars_)
    mon, nmon, NF = nf_matrix(Gb, vars_, D, order)
    midx = {m: i for i, m in enumerate(mon)}
    NFm = sps.lil_matrix((len(nmon), len(mon)))
    for i, d in enumerate(NF):
        for j, v in d.items():
            NFm[j, i] = float(v)
    NFm = NFm.tocsr()
    gd = [dense(g, vars_, D) for g in gens]
    gdeg = [max(1, sp.Poly(g, *vars_).total_degree()) for g in gens]
    flat_idx = np.full((D + 1,) * nv, -1, dtype=np.int64)
    for m, i in midx.items():
        flat_idx[m] = i
    prods, rows, cols, vals = [], [], [], []

    def add_col(arr, label):
        j = len(prods)
        prods.append(label)
        nz = np.nonzero(arr)
        fi = flat_idx[nz]
        rows.extend(fi.tolist()); cols.extend([j] * len(fi)); vals.extend(arr[nz].tolist())

    one = np.zeros((D + 1,) * nv); one[(0,) * nv] = 1.0

    def rec(i, arr, d, label):
        if len(prods) > max_products:
            raise RuntimeError("too many products")
        if i == len(gens):
            add_col(arr, tuple(label)); return
        k = 0
        cur = arr
        while d + k * gdeg[i] <= D and (k == 0 or i not in lp_exclude):
            rec(i + 1, cur, d + k * gdeg[i], label + [k])
            k += 1
            if d + k * gdeg[i] <= D and i not in lp_exclude:
                cur = conv(cur, gd[i], D)
    rec(0, one, 0, [])
    nP = len(prods)
    A = NFm @ sps.csc_matrix((vals, (rows, cols)), shape=(len(mon), nP))
    A = sps.csc_matrix(A)
    A.eliminate_zeros()
    Hp = sp.Poly(sp.expand(H), *vars_)
    _, Hr = sp.reduced(Hp.as_expr() - (0 if eps == 'auto' else eps), Gb, *vars_, order=order)
    tgt = {k: sp.Rational(v) for k, v in sp.Poly(Hr, *vars_).terms()} if Hr != 0 else {}
    nidx = {k: j for j, k in enumerate(nmon)}
    f = np.zeros(len(nmon))
    for k, v in tgt.items():
        f[nidx[k]] = float(v)
    nrm = np.sqrt(np.asarray(A.multiply(A).sum(axis=0))).ravel()
    nrm[nrm == 0] = 1
    As = A @ sps.diags(1 / nrm)
    if verbose:
        print(f"  LP {len(nmon)} rows (normal monomials) x {nP} products (D={D}), built {time.time()-t0:.1f}s",
              flush=True)
    c0 = nidx.get((0,) * nv)
    x1 = None
    if eps == 'auto':
        # phase 1: largest margin eps (extra column = the constant 1)
        ecol = sps.csc_matrix(([1.0], ([c0], [0])), shape=(len(nmon), 1))
        f0 = f.copy()
        x1, _ = solve_lp_basis(sps.hstack([As, ecol]).tocsc(), f0, np.concatenate([np.zeros(nP), [-1.0]]),
                               np.zeros(nP + 1, bool))
        if x1 is None:
            if verbose:
                print("  LP (max eps) failed", flush=True)
            return None
        emax = x1[-1]
        from fractions import Fraction
        fr = Fraction(emax / 2).limit_denominator(1000)
        eps = sp.Rational(fr.numerator, fr.denominator)
        if verbose:
            print(f"  max margin eps = {emax:.4g}; using eps = {eps}", flush=True)
        if eps <= 0:
            return None
        _, Hr = sp.reduced(Hp.as_expr() - eps, Gb, *vars_, order=order)
        tgt = {k: sp.Rational(v) for k, v in sp.Poly(Hr, *vars_).terms()} if Hr != 0 else {}
        f = np.zeros(len(nmon))
        for k, v in tgt.items():
            f[nidx[k]] = float(v)
    if phase2 is None:
        phase2 = os.environ.get('HANDELMAN_PHASE2', '1') == '1'
    if phase2 or x1 is None:
        x, bcols = solve_lp_basis(As, f, np.ones(nP), np.zeros(nP, bool))
    else:
        # phase-1 vertex at eps_max is a certificate for eps_max; with eps = eps_max/2 the slack eps_max/2
        # stays in the constant term (absorbed by rounding)
        x, bcols = x1[:-1], None
    if x is None:
        if verbose:
            print("  LP status:", bcols, f"({time.time()-t0:.1f}s)", flush=True)
        return None
    if verbose:
        print(f"  LP solved ({time.time()-t0:.1f}s), {int(np.sum(x > 0))} positive multipliers", flush=True)
    if rounding is not None:
        lamf = {prods[j]: x[j] / nrm[j] for j in range(nP) if x[j] > 0}
        res = round_absorb(Hp.as_expr(), gens, Gb, vars_, lamf, eps, rounding[0], rounding[1],
                           order=order, den=den, verbose=verbose)
        if res is not None:
            res['D'] = D
            return res
        if verbose:
            print("  rounding failed; exact vertex instead", flush=True)
    gp = [sp.Poly(g, *vars_) for g in gens]

    def exact_poly(j):
        p = sp.Poly(1, *vars_)
        for k, e in enumerate(prods[j]):
            if e:
                p = p * gp[k] ** e
        return p

    def exact_nf(j):
        out = {}
        for m, v in exact_poly(j).terms():
            for jj, w in NF[midx[m]].items():
                out[jj] = out.get(jj, 0) + sp.Rational(v) * w
        return {k: v for k, v in out.items() if v != 0}

    def fq(v):
        q_ = sp.Rational(v)
        return flint.fmpq(int(q_.p), int(q_.q))

    def solve_on(colset):
        ecols = [exact_nf(j) for j in colset]
        Maug = flint.fmpq_mat(len(nmon), len(colset) + 1)
        for jj, ec in enumerate(ecols):
            for r, v in ec.items():
                Maug[r, jj] = fq(v)
        for k, v in tgt.items():
            Maug[nidx[k], len(colset)] = fq(v)
        R, rank = Maug.rref()
        sol_ = {}
        for r in range(rank):
            piv = next(cc for cc in range(len(colset) + 1) if R[r, cc] != 0)
            if piv == len(colset):
                return None
            sol_[colset[piv]] = R[r, len(colset)]
        return sol_

    supp = [j for j in range(nP) if x[j] > 1e-12]
    vals_ = solve_on(supp)
    if vals_ is None or any(v < 0 for v in vals_.values()):
        if verbose:
            print("  support re-solve failed; trying basis", flush=True)
        vals_ = solve_on(bcols)
        if vals_ is None or any(v < 0 for v in vals_.values()):
            if verbose:
                print("  exact re-solve failed", flush=True)
            return None
    lam = {prods[j]: sp.Rational(int(v.p), int(v.q)) for j, v in vals_.items() if v != 0}
    tot = Hp.as_expr() - eps
    S = 0
    for j, v in vals_.items():
        if v != 0:
            S += sp.Rational(int(v.p), int(v.q)) * exact_poly(j).as_expr()
    diff = sp.expand(tot - S)
    cof, r = sp.reduced(diff, Gb, *vars_, order=order)
    if r != 0:
        if verbose:
            print("  identity check FAILED (remainder nonzero)", flush=True)
        return None
    if verbose:
        maxden = max([v.q for v in lam.values()] + [1])
        print(f"  exact certificate: {len(lam)} products, eps={eps}, max denominator {maxden}, cofactor "
              f"terms {[len(sp.Poly(cc, *vars_).terms()) if cc != 0 else 0 for cc in cof]}, verified "
              f"({time.time()-t0:.1f}s)", flush=True)
    return dict(lam=lam, eps=eps, D=D, cof=[sp.expand(cc) for cc in cof])


def round_absorb(H, gens, Gb, vars_, lam_float, eps, var_rep, one_minus_rep, order='grevlex',
                 den=10**6, verbose=True):
    """Turn a floating LP solution into an exact certificate with small denominators.

    lam_float: {exponent tuple over gens: float}. Rounds every multiplier to a rational with denominator
    <= den, computes the exact residual r = NF(H - eps - sum lam~ prod g) = sum_k r_k m_k over normal monomials,
    and absorbs it: r_k m_k (r_k > 0) is a product of generators (via var_rep: variable -> exponent tuple),
    and r_k m_k = -|r_k| = -|r_k| + |r_k| (1 - m_k) with 1 - m_k telescoped into products of generators via
    one_minus_rep: variable -> [(coef, exponent tuple)] representing 1 - v. Needs sum_{r_k<0} |r_k| < eps.
    Returns dict(lam, eps (final), cof) or None."""
    from fractions import Fraction
    ng = len(gens)
    gp = [sp.Poly(g, *vars_) for g in gens]

    def poly_of(al):
        p = sp.Poly(1, *vars_)
        for k, e in enumerate(al):
            if e:
                p = p * gp[k] ** e
        return p
    lam = {}
    for al, v in lam_float.items():
        fr = Fraction(round(v * den), den)      # common denominator: residual stays small-denominator
        if fr > 0:
            lam[al] = sp.Rational(fr.numerator, fr.denominator)
    S = sp.Poly(0, *vars_)
    for al, v in lam.items():
        S += v * poly_of(al)
    diff = sp.expand(sp.Poly(H, *vars_).as_expr() - eps - S.as_expr())
    _, r = sp.reduced(diff, Gb, *vars_, order=order)
    rterms = sp.Poly(r, *vars_).terms() if r != 0 else []
    negsum = sum(-sp.Rational(v) for m, v in rterms if v < 0)
    if verbose:
        print(f"  rounding (den {den}): residual {len(rterms)} terms, negative mass {float(negsum):.3g} "
              f"vs eps {float(eps):.3g}", flush=True)
    if negsum >= eps:
        return None

    def add(al, v):
        lam[al] = lam.get(al, 0) + v

    def mono_tuple(m):
        al = [0] * ng
        for vi, e in enumerate(m):
            for k, ee in enumerate(var_rep[vi]):
                al[k] += ee * e
        return tuple(al)

    def one_minus(m):
        """1 - prod v_i^{m_i} as [(coef, exponent tuple)], telescoping variable by variable."""
        out = []
        prefix = [0] * len(m)
        for vi, e in enumerate(m):
            for j in range(e):
                # prefix * v_vi^j * (1 - v_vi)
                mm = list(prefix); mm[vi] += j
                base = mono_tuple(mm)
                for coef, al in one_minus_rep[vi]:
                    out.append((coef, tuple(x + y for x, y in zip(base, al))))
            prefix[vi] += e
        return out
    for m, v in rterms:
        v = sp.Rational(v)
        if sum(m) == 0:
            eps = eps + v
            continue
        if v > 0:
            add(mono_tuple(m), v)
        else:
            eps = eps + v        # v < 0: -|v| m = -|v| + |v| (1 - m)
            for coef, al in one_minus(m):
                add(al, -v * coef)
    assert eps > 0
    # exact verification and cofactor
    S = sp.Poly(eps, *vars_)
    for al, v in lam.items():
        S += v * poly_of(al)
    diff = sp.expand(sp.Poly(H, *vars_).as_expr() - S.as_expr())
    cof, r2 = sp.reduced(diff, Gb, *vars_, order=order)
    assert r2 == 0, "absorption failed"
    if verbose:
        maxden = max(v.q for v in lam.values())
        print(f"  exact rounded certificate: {len(lam)} products, eps = {eps} (~{float(eps):.3g}), "
              f"max denominator {maxden}", flush=True)
    return dict(lam=lam, eps=eps, cof=[sp.expand(cc) for cc in cof])
