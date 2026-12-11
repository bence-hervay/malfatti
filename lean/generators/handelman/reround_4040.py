"""Re-round an exact (huge-denominator) vertex certificate of type4040_certs.py to a small common denominator
(round-and-absorb, handelman.round_absorb).

    python reround_4040.py X alloc den_exponent

Reads data/type4040_<X>_<alloc>.json, keeps the vertex certificate as data/type4040_<X>_<alloc>.vertex.json and
writes the re-rounded one in its place. Used for a_210 and b_210 with den_exponent 7."""
import os
import sys

import certdata
from handelman import round_absorb
from type4040_certs import GENS, Q, V, rounding_reps, target

X, alloc, k = sys.argv[1], sys.argv[2], int(sys.argv[3])
fn = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'data', f"type4040_{X}_{alloc}.json")
cert = certdata.load(fn)
names = cert['gnames']
lamf = {al: float(v) for al, v in cert['lam'].items()}
vr, om = rounding_reps(names)
res = round_absorb(target(X, alloc), [GENS[n][0] for n in names], [Q], V, lamf, cert['eps'], vr, om, den=10**k)
if res is None:
    print("re-rounding failed")
else:
    res['D'] = cert['D']
    res['gnames'] = names
    certdata.save(cert, fn[:-len('.json')] + '.vertex.json')
    certdata.save(res, fn)
    print("saved", fn, len(res['lam']), "products")
