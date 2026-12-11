"""Emit Lean certificate lemmas from exact certificates (found by `handelman.certify_mod`, stored in `data/`).

For a certificate of  M * H = eps + sum lam prod g  (M = (a + b)^k, checked modulo the quadric h) we emit

    lemma <name>_cert (a b c : ℝ) (h : a * b + b * c + c * a = 1) :
        M * (<H>) = eps + sum lam * prod g := by
      linear_combination (<cof>) * h

    lemma <name>_pos {a b c : ℝ} (h : ...) (g₁ : 0 ≤ ...) ... : 0 < M * (<H>) := by
      rw [<name>_cert a b c h]; positivity

`positivity` closes `0 ≤ (1 - a)` etc. from the hypotheses (atoms are matched syntactically).
"""
import argparse
import os

import sympy as sp

a, b, c = sp.symbols('a b c')

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, 'data')


def comparison_dir(description):
    """Parse `--out DIR` (the Lean project, default: the one this script lives in) and return the directory of
    the modules `Modules.Comparison.*` in it."""
    ap = argparse.ArgumentParser(description=description)
    ap.add_argument('--out', default=os.path.dirname(os.path.dirname(HERE)),
                    help='Lean project root to write into (default: %(default)s)')
    return os.path.join(ap.parse_args().out, 'Modules', 'Comparison')


def lean_term(glean, al, v):
    """Lean text of `v * prod glean_k ^ al_k` (explicit `ℕ` exponents keep elaboration fast)."""
    fs = []
    for g, k in zip(glean, al):
        if k == 1:
            fs.append(g)
        elif k > 1:
            fs.append(f"{g} ^ ({k} : ℕ)")
    qq = sp.Rational(v)
    coef = f"{qq.p}" if qq.q == 1 else f"({qq.p} / {qq.q})"
    return " * ".join([coef] + fs)


def lean_poly(p, vars_, vlean):
    """A sympy polynomial as Lean text (sum of rational multiples of monomials)."""
    P = sp.Poly(p, *vars_)
    terms = []
    for m, v in sorted(P.terms()):
        qq = sp.Rational(v)
        coef = f"{qq.p}" if qq.q == 1 else f"({qq.p} / {qq.q})"
        fs = []
        for vl, e in zip(vlean, m):
            if e == 1:
                fs.append(vl)
            elif e > 1:
                fs.append(f"{vl} ^ ({e} : ℕ)")
        terms.append(" * ".join([coef] + fs))
    return "(" + " + ".join(terms) + ")" if terms else "0"


def emit(name, Hlean, mult_lean, gens, cert, cof, doc):
    """gens: list of (sympy, lean text, hypothesis statement) in certificate order."""
    lam, eps = cert['lam'], cert['eps']
    glean = [g[1] for g in gens]
    terms = "\n      + ".join(lean_term(glean, al, v) for al, v in sorted(lam.items()))
    e = sp.Rational(eps)
    lhs = f"{mult_lean} * ({Hlean})" if mult_lean else f"({Hlean})"
    out = [f"/-- {doc} -/",
           f"lemma {name}_cert (a b c : ℝ) (h : a * b + b * c + c * a = 1) :",
           f"    {lhs}",
           f"    = {e.p} / {e.q}\n      + {terms} := by"]
    if cof == 0:
        out.append("  ring")
    else:
        out.append(f"  linear_combination {lean_poly(cof, (a, b, c), ('a', 'b', 'c'))} * h")
    out.append("")
    hyps = " ".join(f"(g{k} : {g[2]})" for k, g in enumerate(gens))
    out.append(f"lemma {name}_pos {{a b c : ℝ}} (h : a * b + b * c + c * a = 1)\n    {hyps} :")
    out.append(f"    0 < {lhs} := by")
    out.append(f"  rw [{name}_cert a b c h]")
    out.append("  positivity")
    out.append("")
    return "\n".join(out)


def balanced_sum(terms):
    """Lean text of a sum as a balanced binary tree of `+`: `ring` merges sorted sums, so a balanced tree costs
    O(n log n) merge steps where a left-nested sum of n terms costs O(n^2) (time and proof size)."""
    if len(terms) == 1:
        return terms[0]
    m = len(terms) // 2
    return "(" + balanced_sum(terms[:m]) + " + " + balanced_sum(terms[m:]) + ")"


def bpoly(p):
    """A sympy polynomial in a, b, c as a balanced Lean sum."""
    P = sp.Poly(p, a, b, c)
    terms = []
    for m, v in sorted(P.terms()):
        qq = sp.Rational(v)
        coef = f"{qq.p}" if qq.q == 1 else f"({qq.p} / {qq.q})"
        fs = []
        for vl, e in zip(('a', 'b', 'c'), m):
            if e == 1:
                fs.append(vl)
            elif e > 1:
                fs.append(f"{vl} ^ ({e} : ℕ)")
        terms.append(" * ".join([coef] + fs))
    return balanced_sum(terms) if terms else "0"


def sympify_lean(txt):
    """Parse the Lean text of a polynomial expression in a, b, c back into sympy (`^` -> `**`)."""
    return sp.sympify(txt.replace("^", "**").replace("\n", " "), locals={'a': a, 'b': b, 'c': c})


def emit_chunked(name, Hlean, gens, sym_gens, cert, cof, doc, chunk=100, heartbeats=1000000, group=3,
                 sections=False, split_after=None, split_hq=False):
    """Like `emit`, for large certificates (time and memory per declaration stay small).

    The products are split into chunks S_0, ..., S_k and accumulated into expanded polynomials:
    `name_acc0 : ε + S_0 = A_0`, `name_acc<j> : A_{j-1} + S_j = A_j` (each by `ring1`). The identity
    `name_cert : H = ε + S_0 + ... + S_k` rewrites the left-nested sum to `A_k` and is then a single
    `linear_combination` between `H`, `A_k` and the ideal cofactor. sym_gens: the generators as sympy
    expressions (same order as gens)."""
    lam, eps = cert['lam'], cert['eps']
    glean = [g[1] for g in gens]
    items = sorted(lam.items())
    chunks = [items[i:i + chunk] for i in range(0, len(items), chunk)]
    hb = f"set_option maxHeartbeats {heartbeats} in\nset_option maxRecDepth 100000 in\n"
    e = sp.Rational(eps)
    V3, L3 = (a, b, c), ('a', 'b', 'c')
    out, S = [], []
    secs = []
    acc = e
    prev = f"{e.p} / {e.q}"
    for j, ch in enumerate(chunks):
        Sj = "(" + balanced_sum([lean_term(glean, al, v) for al, v in ch]) + ")"
        acc = sp.expand(acc + sum(sp.Rational(v) * sp.Mul(*[g ** k for g, k in zip(sym_gens, al)])
                                  for al, v in ch))
        Aj = bpoly(acc)
        S.append(Sj)
        out += [hb + f"/-- Partial sum {j} of `{name}_cert`, expanded. -/",
                f"lemma {name}_acc{j} (a b c : ℝ) :",
                f"    {prev}\n      + {Sj}",
                f"    = {Aj} := by",
                "  ring1", ""]
        prev = Aj
        if (j in split_after) if split_after is not None else ((j + 1) % group == 0):
            secs.append("\n".join(out)); out = []
    lhs = f"({Hlean})"
    rws = ", ".join(f"{name}_acc{j} a b c" for j in range(len(chunks)))
    # H and the ideal part, expanded in their own lemmas: the identity is then a sum of expanded polynomials
    Hexp = sp.expand(sympify_lean(Hlean))
    Cexp = sp.expand(cof * (a * b + b * c + c * a - 1))
    assert sp.expand(Hexp - acc - Cexp) == 0, "certificate identity fails"
    if out:
        secs.append("\n".join(out)); out = []
    out += [hb + f"/-- `{name}`: the left side, expanded. -/",
            f"lemma {name}_h (a b c : ℝ) :",
            f"    {lhs}",
            f"    = {bpoly(Hexp)} := by",
            "  ring1", ""]
    if split_hq:
        secs.append("\n".join(out)); out = []
    out += [hb + f"/-- `{name}`: the ideal part, expanded. -/",
            f"lemma {name}_q (a b c : ℝ) :",
            f"    {bpoly(cof)} * (a * b + b * c + c * a - 1)",
            f"    = {bpoly(Cexp)} := by",
            "  ring1", ""]
    secs.append("\n".join(out)); out = []
    out += [hb + f"/-- {doc} -/",
            f"lemma {name}_cert (a b c : ℝ) (h : a * b + b * c + c * a = 1) :",
            f"    {lhs}",
            f"    = {e.p} / {e.q}\n      + " + "\n      + ".join(S) + " := by",
            f"  rw [{rws}, {name}_h a b c]",
            f"  have hq := {name}_q a b c",
            "  rw [h, sub_self, mul_zero] at hq",
            "  linear_combination -hq", ""]
    hyps = " ".join(f"(g{k} : {g[2]})" for k, g in enumerate(gens))
    out.append(hb + f"lemma {name}_pos {{a b c : ℝ}} (h : a * b + b * c + c * a = 1)\n    {hyps} :")
    out.append(f"    0 < {lhs} := by")
    out.append(f"  rw [{name}_cert a b c h]")
    out.append("  positivity")
    out.append("")
    secs.append("\n".join(out))
    return secs if sections else "\n\n".join(secs)


IMPORTS = """import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Basic.Real.Basic
"""


def write_sections(secs, leandir, sub, base, namespace, top_path, top_doc):
    """Write certificate sections to `leandir/<sub>/<base>_part<k>.lean` (last one `<base>.lean`), chained by
    imports (Lake then builds them one after the other, one Lean process each), and a top file `top_path`
    importing the last one and carrying the documentation `top_doc`. `leandir` is the directory of the
    module namespace `Modules.Comparison`."""
    import os
    os.makedirs(f"{leandir}/{sub}", exist_ok=True)
    prev = None
    for k, txt in enumerate(secs):
        mod = base if k == len(secs) - 1 else f"{base}_part{k}"
        head = IMPORTS if prev is None else f"import Modules.Comparison.{sub}.{prev}\n"
        body = (head + f"\n/-! Generated certificate `{base}`, part {k}; see `{top_path.split('/')[-1]}`. -/\n\n"
                f"namespace {namespace}\n\n" + txt + f"\nend {namespace}\n")
        open(f"{leandir}/{sub}/{mod}.lean", 'w').write(body)
        prev = mod
    open(f"{leandir}/{top_path}", 'w').write(f"import Modules.Comparison.{sub}.{prev}\n\n" + top_doc)
