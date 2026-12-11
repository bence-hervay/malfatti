"""The certificate of Modules/Comparison/Goldberg.lean (Goldberg 1967: the Malfatti circles are never optimal).

    python goldberg.py [--lean]

prints a numerical check and the certificate; with --lean also its Lean text, the right-hand side of
`goldberg_certificate` (pasted into the Lean file by hand).

Setting: unit inradius, t = (a, b, c) on the quadric ab + bc + ca = 1, 0 < t < 1.
Malfatti radii r_a = (1 + a)/((1 + b)(1 + c)) etc., so with P = (1 + a)(1 + b)(1 + c)

    M = r_a^2 + r_b^2 + r_c^2 = ((1 + a)^4 + (1 + b)^4 + (1 + c)^4) / P^2.

Comparison arrangement: incircle + first chain disc in the two corners with the LARGER t (c = min t).
Its area is G = 1 + a^4 + b^4.  Numerically M < G everywhere, min relative gap 1.358 % at the
equilateral triangle, so no split by greedy region is needed: one arrangement wins everywhere.

Polynomial form.  (a + b)(1 + c) = a + b + 1 - ab =: K on the quadric, so (a + b)^4 P^2 (G - M) is

    H(a, b) = G ((1 + a)(1 + b) K (a + b))^2 - K^4 - (a + b)^4 ((1 + a)^4 + (1 + b)^4),

a polynomial of degree 14 in (a, b) only.  The region {c <= a, c <= b, a <= 1, b <= 1} becomes
    1 - a >= 0, 1 - b >= 0, h_a = a^2 + 2ab - 1 >= 0, h_b = b^2 + 2ab - 1 >= 0, a >= 0, b >= 0
(h_a = (a - c)(a + b) on the quadric).  It is compact (a, b in [sqrt 2 - 1, 1]) and contains the
degenerate closure points: c -> 0 is (a, b) = (1, 1); a -> 1 is the arc b + c + bc = 1.
H > 0 on all of it, including the closure, so no special treatment of the boundary is needed.

Certificate (Handelman type, found by LP, then made exact over Q):
    H = eps + sum_k lam_k * (1 - a)^i (1 - b)^j h_a^k h_b^l a^m b^n,   lam_k >= 0, eps = 1/10,
with total degree <= 14.  Each term is >= 0 on the region, so H >= eps > 0.  Lean checks the identity
with `ring` and the sign of each term with `positivity`.

The LP is solved by HiGHS dual simplex; the support of the basic solution is then re-solved exactly in
rationals (sympy), and the identity is re-verified exactly before anything is emitted.
"""
import sys

import numpy as np
import sympy as sp
from scipy.optimize import linprog

a, b, c = sp.symbols('a b c')
x, y, z = sp.symbols('x y z')


def malfatti_polys():
    P = (1 + a) * (1 + b) * (1 + c)
    G = 1 + a**4 + b**4
    F = G * P**2 - ((1 + a)**4 + (1 + b)**4 + (1 + c)**4)
    K = a + b + 1 - a * b
    H = G * ((1 + a) * (1 + b) * K * (a + b))**2 - K**4 - (a + b)**4 * ((1 + a)**4 + (1 + b)**4)
    H = sp.expand(H)
    # sanity: H = (a+b)^4 F on the quadric
    chk = sp.simplify(sp.together(F.subs(c, (1 - a * b) / (a + b)) * (a + b)**4) - H)
    assert chk == 0
    return F, H


GENS = {  # name: (sympy poly, Lean text)
    'ga': (1 - a, '(1 - a)'),
    'gb': (1 - b, '(1 - b)'),
    'ha': (a**2 + 2 * a * b - 1, '(a ^ 2 + 2 * a * b - 1)'),
    'hb': (b**2 + 2 * a * b - 1, '(b ^ 2 + 2 * a * b - 1)'),
    'a': (a, 'a'),
    'b': (b, 'b'),
}


def handelman(H, D=14, eps=sp.Rational(1, 10)):
    names = list(GENS)
    gp = {n: sp.Poly(GENS[n][0], a, b) for n in names}
    degs = [gp[n].total_degree() for n in names]
    prods = []
    def rec(i, cur, d):
        if i == len(names):
            prods.append(tuple(cur)); return
        k = 0
        while d + k * degs[i] <= D:
            rec(i + 1, cur + [k], d + k * degs[i]); k += 1
    rec(0, [], 0)
    mons = [(i, j) for i in range(D + 1) for j in range(D + 1 - i)]
    midx = {m: k for k, m in enumerate(mons)}
    pw = {}
    def gpow(n, k):
        if (n, k) not in pw:
            pw[(n, k)] = gp[n]**k
        return pw[(n, k)]
    def prod_poly(al):
        p = sp.Poly(1, a, b)
        for n, k in zip(names, al):
            if k:
                p = p * gpow(n, k)
        return p
    cols = [dict(prod_poly(al).terms()) for al in prods]
    A = np.zeros((len(mons), len(prods)))
    for k, col in enumerate(cols):
        for m, v in col.items():
            A[midx[m], k] = float(v)
    target = dict(sp.Poly(H - eps, a, b).terms())
    f = np.zeros(len(mons))
    for m, v in target.items():
        f[midx[m]] = float(v)
    nrm = np.linalg.norm(A, axis=0)
    # objective: sum nrm_k * y_k on the scaled variables y_k = nrm_k lam_k; this choice gave the
    # smallest exact certificate (91 products, short rationals) among the few tried
    res = linprog(nrm / nrm.max(), A_eq=A / nrm, b_eq=f, bounds=(0, None), method='highs-ds')
    assert res.status == 0, res.message
    xs = res.x / nrm
    S = [k for k in range(len(prods)) if xs[k] > 1e-14]
    Msys = sp.Matrix(len(mons), len(S), lambda i, j: cols[S[j]].get(mons[i], 0))
    rhs = sp.Matrix(len(mons), 1, lambda i, j: target.get(mons[i], 0))
    sol, params = Msys.gauss_jordan_solve(rhs)
    sol = sol.subs({p: 0 for p in params})
    lam = {prods[S[j]]: sp.Rational(sol[j]) for j in range(len(S)) if sol[j] != 0}
    assert all(v > 0 for v in lam.values()), "exact solution has a negative multiplier"
    tot = sp.Poly(eps, a, b)
    for al, v in lam.items():
        tot += v * prod_poly(al)
    assert (tot - sp.Poly(H, a, b)).is_zero, "identity check failed"
    return names, lam, eps


def lean_term(names, al, v):
    fs = []
    for n, k in zip(names, al):
        if k == 1:
            fs.append(GENS[n][1])
        elif k > 1:
            # explicit `ℕ` exponents: elaborating ~100 bare `^ k` in ℝ costs ~80 s of
            # default-instance resolution; with the ascription it is ~0.1 s
            fs.append(f"{GENS[n][1]} ^ ({k} : ℕ)")
    q = sp.Rational(v)
    coef = f"{q.p}" if q.q == 1 else f"({q.p} / {q.q})"
    return " * ".join([coef] + fs)


def tangency():
    """Malfatti circles in corners x, y (third corner z) are tangent: the distance between their
    touching points on the common side, (1 - r_x) 2x/(1 - x^2) + (1 - r_y) 2y/(1 - y^2), equals
    2 sqrt(r_x r_y) = 2/(1 + z).  Prints the cofactor of the quadric relation."""
    R = x * y + y * z + z * x - 1
    rx = (1 + x) / ((1 + y) * (1 + z)); ry = (1 + y) / ((1 + x) * (1 + z))
    T = (1 - rx) * x / (1 - x**2) + (1 - ry) * y / (1 - y**2)
    n, d = sp.fraction(sp.together(T - 1 / (1 + z)))
    q, r = sp.reduced(sp.expand(n), [R], x, y, z)
    assert r == 0
    print("tangency: numerator of T - 1/(1+z) =", sp.factor(q[0]), "* R ; denominator", sp.factor(d))
    assert sp.simplify(rx * ry - 1 / (1 + z)**2) == 0


def numeric_margin(N=1500):
    worst = (9, None)
    for av in np.linspace(1 / np.sqrt(3), 1, N):
        for bv in np.linspace(0.3, 1, N):
            cv = (1 - av * bv) / (av + bv)
            if not (0 < cv <= min(av, bv)):
                continue
            P = (1 + av) * (1 + bv) * (1 + cv)
            M = ((1 + av)**4 + (1 + bv)**4 + (1 + cv)**4) / P**2
            G = 1 + av**4 + bv**4
            worst = min(worst, ((G - M) / G, (av, bv, cv)))
    print("min relative margin (G - M)/G on a grid: %.5f at t = %s" % (worst[0], worst[1]))


if __name__ == '__main__':
    F, H = malfatti_polys()
    print("H: degree", sp.Poly(H, a, b).total_degree(), "terms", len(sp.Poly(H, a, b).terms()))
    numeric_margin()
    tangency()
    names, lam, eps = handelman(H)
    print("Handelman certificate: %d terms, eps = %s, verified exactly" % (len(lam), eps))
    if '--lean' in sys.argv:
        body = "\n      + ".join(lean_term(names, al, v) for al, v in sorted(lam.items()))
        print(f"  {eps.p} / {eps.q}\n      + {body}")
