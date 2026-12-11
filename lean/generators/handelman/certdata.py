"""Exact certificates as JSON files (in `data/`), the interface between the search and the Lean emitter.

A certificate of `H > 0` on a region cut out by generators `g_k >= 0`, modulo `ab + bc + ca = 1`, is

    H = eps + sum_alpha lam_alpha * prod_k g_k^alpha_k + cof * (ab + bc + ca - 1)

with rational `eps > 0`, `lam_alpha > 0`. On disk:

    {"D": total degree, "gnames": generator names (see the search script),
     "eps": "p/q",
     "lam": [[alpha, "p/q"], ...]               one product per line, sorted by alpha,
     "cof": [[[[i, j, k], "p/q"], ...]]}        the cofactor's terms c * a^i b^j c^k

`load` returns the dict the emitter expects: `lam` as {tuple: sympy Rational}, `cof` as sympy expressions.
"""
import json

import sympy as sp

a, b, c = sp.symbols('a b c')
V = (a, b, c)


def save(cert, path):
    """Write `cert` (dict with D, gnames, eps, lam, cof) to `path`."""
    lam = [json.dumps([list(al), str(sp.Rational(v))]) for al, v in sorted(cert['lam'].items())]
    cof = [json.dumps([[list(m), str(sp.Rational(v))] for m, v in sorted(sp.Poly(q, *V).terms())]
                      if q != 0 else []) for q in cert['cof']]
    with open(path, 'w') as f:
        f.write('{"D": %d,\n "gnames": %s,\n "eps": "%s",\n' % (cert['D'], json.dumps(cert['gnames']),
                                                             sp.Rational(cert['eps'])))
        f.write(' "lam": [\n  ' + ',\n  '.join(lam) + '],\n')
        f.write(' "cof": [\n  ' + ',\n  '.join(cof) + ']}\n')


def load(path):
    """Read a certificate written by `save`."""
    with open(path) as f:
        d = json.load(f)
    lam = {tuple(al): sp.Rational(v) for al, v in d['lam']}
    cof = [sp.Add(*[sp.Rational(v) * a**m[0] * b**m[1] * c**m[2] for m, v in terms]) for terms in d['cof']]
    return dict(D=d['D'], gnames=d['gnames'], eps=sp.Rational(d['eps']), lam=lam, cof=cof)
