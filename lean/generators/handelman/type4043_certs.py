"""Certificate for type 4.043: Malfatti triple + the disc in the interstice of the three Malfatti circles.

Descartes: k4 = k1 + k2 + k3 + 2 sqrt(k1 k2 + k2 k3 + k3 k1) with k_x = P/(1+x)^2 (P = (1+a)(1+b)(1+c)), and
k1 k2 + k2 k3 + k3 k1 = S := (1+a)^2 + (1+b)^2 + (1+c)^2. So k4 = E/P + 2 sqrt(S), E = sum_x prod_{y != x} (1+y)^2.
The radius 1/k4 decreases in sqrt(S), and sqrt(S) >= L := (577/1000)(3 + a + b + c) (QM-AM: S >= (3+a+b+c)^2/3,
and 0.577^2 < 1/3). Hence r4 <= P/(E + 2 L P), and it suffices that (one chain disc per corner beats it, scan)

    (1 + a^4 + b^4 + c^4) P^2 (E + 2LP)^2 - ((1+a)^4 + (1+b)^4 + (1+c)^4) (E + 2LP)^2 - P^4 > 0

on the sorted region 1 >= a >= b >= c >= 0 (the arrangement and the comparison value are symmetric), modulo
the quadric. Degree 18.
"""
import os

import certdata
import numpy as np
import sympy as sp

a, b, c = sp.symbols('a b c')
V = (a, b, c)
Q = a * b + b * c + c * a - 1
P = (1 + a) * (1 + b) * (1 + c)
E = (1 + b)**2 * (1 + c)**2 + (1 + a)**2 * (1 + c)**2 + (1 + a)**2 * (1 + b)**2
L = sp.Rational(577, 1000) * (3 + a + b + c)
K = E + 2 * L * P
H = sp.expand((1 + a**4 + b**4 + c**4) * P**2 * K**2 - ((1 + a)**4 + (1 + b)**4 + (1 + c)**4) * K**2 - P**4)
GENS = [1 - a, a - b, b - c, c, a, b]
NAMES = ['ga', 'ab', 'bc', 'c', 'a', 'b']


def check_margin(N=400):
    worst = 9
    for av in np.linspace(1 / np.sqrt(3), 0.99999, N):
        for bv in np.linspace(0.4, av, N):
            cv = (1 - av * bv) / (av + bv)
            if not (0 < cv <= bv):
                continue
            Pv = (1 + av) * (1 + bv) * (1 + cv)
            Ev = (1 + bv)**2 * (1 + cv)**2 + (1 + av)**2 * (1 + cv)**2 + (1 + av)**2 * (1 + bv)**2
            Lv = 0.577 * (3 + av + bv + cv)
            M = ((1 + av)**4 + (1 + bv)**4 + (1 + cv)**4) / Pv**2
            A = M + (Pv / (Ev + 2 * Lv * Pv))**2
            G = 1 + av**4 + bv**4 + cv**4
            worst = min(worst, (G - A) / G)
    print("min relative margin with the L bound: %.3f%%" % (worst * 100), flush=True)


if __name__ == '__main__':
    from handelman import certify_mod  # the LP search needs highspy and python-flint
    check_margin()
    e = lambda k: tuple(1 if j == k else 0 for j in range(6))
    add = lambda *ts: tuple(sum(z) for z in zip(*ts))
    reps = ([e(4), e(5), e(3)], [[(1, e(0))], [(1, e(0)), (1, e(1))], [(1, e(0)), (1, e(1)), (1, e(2))]])
    dH = sp.Poly(H, *V).total_degree()
    print("deg H =", dH, flush=True)
    cert = None
    for D in range(dH, dH + 3, 2):
        cert = certify_mod(H, GENS, [Q], V, D, eps='auto', rounding=reps, den=10**5, lp_exclude=(4, 5))
        if cert:
            break
    if cert:
        cert['gnames'] = NAMES
        certdata.save(cert, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'data', 'type4043.json'))
