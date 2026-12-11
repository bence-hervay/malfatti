"""Certificates for type 4.040: Malfatti triple + chain disc behind the Malfatti disc of corner X.

Sorted shape a >= b >= c (t-coordinates, ab + bc + ca = 1), P = (1 + a)(1 + b)(1 + c). The Malfatti radius of
corner x is r_x = (1 + x)/((1 + y)(1 + z)) = (1 + x)^2 / P; the chain disc behind it has radius x^2 r_x, so

    A_X = [ (1+a)^4 + (1+b)^4 + (1+c)^4 + X^4 (1+X)^4 ] / P^2 .

The chain disc lies in the corner cell of the Malfatti disc, so the arrangement is a packing for EVERY shape.
Claim: A_X < (chain area of a suitable allocation) on each piece of a split of {1 >= a >= b >= c >= 0}.
Certificate (3 variables, modulo the quadric):

    C P^2 - N_X  =  eps + sum lam * prod g^alpha  +  q * (ab + bc + ca - 1)

with generators among 1 - a, a - b, b - c, c and region generators (c - a^2, a^2 - c, b - a^3, a^3 - b).

Usage: python type4040_certs.py [X ...]      (writes data/type4040_<X>_<alloc>.json, skips existing files)

Provenance of the certificates in data/: they were found by earlier settings of this search (c_111 and b_111 with
HANDELMAN_SOLVER=simplex, the others with the interior point solver; for a_210 and b_210 rounding to denominator
10^5 failed, and the exact vertex solution, with denominators of about 10^170, was re-rounded with
`reround_4040.py X 210 7`). Run today the search finds other certificates: for c_111 one with 347 products and
eps = 30123/50000 instead of 267 products and eps = 6333/10000 (HiGHS 1.16.1, either solver). Any certificate that
passes the exact check here is equally good, and Lean checks whichever one `gen_lean_4040.py` writes.
"""
import os
import sys

import certdata
import sympy as sp

DATA = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'data')

a, b, c = sp.symbols('a b c')
V = (a, b, c)
Q = a * b + b * c + c * a - 1

GENS = {
    'ga': (1 - a, '(1 - a)'),
    'ab': (a - b, '(a - b)'),
    'bc': (b - c, '(b - c)'),
    'c': (c, 'c'),
    'a': (a, 'a'),
    'b': (b, 'b'),
    'R1': (c - a**2, '(c - a ^ 2)'),
    'nR1': (a**2 - c, '(a ^ 2 - c)'),
    'R3': (b - a**3, '(b - a ^ 3)'),
    'nR3': (a**3 - b, '(a ^ 3 - b)'),
}

ALLOC = {  # chain area of an allocation in the sorted corners (a, b, c)
    '111': 1 + a**4 + b**4 + c**4,
    '210': 1 + a**4 + a**8 + b**4,
    '300': 1 + a**4 + a**8 + a**12,
}


def target(X, alloc):
    x = {'a': a, 'b': b, 'c': c}[X]
    P = (1 + a) * (1 + b) * (1 + c)
    N = (1 + a)**4 + (1 + b)**4 + (1 + c)**4 + x**4 * (1 + x)**4
    return sp.expand(ALLOC[alloc] * P**2 - N)


CASES = {
    'c': [('111', [])],
    # 2+1+0 beats the arrangement on the whole of c <= a^2 (scan: relative margin >= 1.07 % there), so the
    # 3+0+0 region needs no separate piece
    'b': [('111', ['R1']), ('210', ['nR1'])],
    'a': [('111', ['R1']), ('210', ['nR1'])],
}

BASE = ['ga', 'ab', 'bc', 'c', 'a', 'b']


def rounding_reps(names):
    e = lambda n: tuple(1 if x == n else 0 for x in names)
    add = lambda *ts: tuple(sum(z) for z in zip(*ts))
    var_rep = [e('a'), e('b'), e('c')]
    one_minus = [[(1, e('ga'))], [(1, e('ga')), (1, e('ab'))], [(1, e('ga')), (1, e('ab')), (1, e('bc'))]]
    return var_rep, one_minus

if __name__ == '__main__':
    from handelman import certify_mod  # the LP search needs highspy and python-flint
    Xs = sys.argv[1:] or ['c', 'b', 'a']
    for X in Xs:
        for alloc, reg in CASES[X]:
            fn = os.path.join(DATA, f"type4040_{X}_{alloc}.json")
            if os.path.exists(fn):
                print(f"X={X} alloc={alloc}: cached", flush=True)
                continue
            H = target(X, alloc)
            dH = sp.Poly(H, *V).total_degree()
            print(f"X={X} alloc={alloc} region={reg}: deg H = {dH}", flush=True)
            names = BASE + reg
            cert = None
            for D in range(dH, dH + 7, 2):
                cert = certify_mod(H, [GENS[n][0] for n in names], [Q], V, D, eps='auto',
                                   rounding=rounding_reps(names), den=10**5,
                                   lp_exclude=(names.index('a'), names.index('b')))
                if cert:
                    break
            if cert:
                cert['gnames'] = names
                certdata.save(cert, fn)
