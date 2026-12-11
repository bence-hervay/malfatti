"""Certificate for type 4.041: Malfatti triple + the Ford gap disc on the side through corners a, b.

No sorting is needed: a numerical scan over shapes shows that the single allocation 1 + 1 + 1 (incircle and one
chain disc per corner, area 1 + a^4 + b^4 + c^4) beats the arrangement at every shape, and that allocation is
symmetric. So one certificate on the whole cube 0 <= a, b, c <= 1 (modulo the quadric) covers every corner
labelling. With P = (1+a)(1+b)(1+c) and W = 2 + a + b:

    (1 + a^4 + b^4 + c^4) P^2 W^4 - ( ((1+a)^4 + (1+b)^4 + (1+c)^4) W^4 + (1+a)^4 (1+b)^4 )
        = eps + sum lam prod g^alpha  (mod ab + bc + ca - 1),   g in {a, b, c, 1-a, 1-b, 1-c}.

(The gap disc has radius (1+a)^2 (1+b)^2 / (P W^2): Ford, 1/sqrt r = 1/sqrt r_a + 1/sqrt r_b.)
"""
import os

import certdata
import sympy as sp

a, b, c = sp.symbols('a b c')
V = (a, b, c)
Q = a * b + b * c + c * a - 1
P = (1 + a) * (1 + b) * (1 + c)
W = 2 + a + b
H = sp.expand((1 + a**4 + b**4 + c**4) * P**2 * W**4
              - (((1 + a)**4 + (1 + b)**4 + (1 + c)**4) * W**4 + (1 + a)**4 * (1 + b)**4))
GENS = [a, b, c, 1 - a, 1 - b, 1 - c]
NAMES = ['a', 'b', 'c', 'ga', 'gb', 'gc']

if __name__ == '__main__':
    from handelman import certify_mod  # the LP search needs highspy and python-flint
    e = lambda k: tuple(1 if j == k else 0 for j in range(6))
    reps = ([e(0), e(1), e(2)], [[(1, e(3))], [(1, e(4))], [(1, e(5))]])
    dH = sp.Poly(H, *V).total_degree()
    print("deg H =", dH, flush=True)
    cert = None
    for D in range(dH, dH + 5, 2):
        cert = certify_mod(H, GENS, [Q], V, D, eps='auto', rounding=reps, den=10**5)
        if cert:
            break
    if cert:
        cert['gnames'] = NAMES
        certdata.save(cert, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'data', 'type4041.json'))
