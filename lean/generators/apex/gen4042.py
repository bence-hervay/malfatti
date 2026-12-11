"""Branch and bound certificate for type 4.042 (exact rational arithmetic).

Real variables (see Modules/Comparison/Config/Apex*.lean):
  x, y, z in (0,1), xy + yz + zx = 1         shape; X = Z+1 (disc A), Y = Z+2 (disc B), Z apex (disc C)
  alpha, beta, gamma, rho in [0,1]           square roots of the radii of A, B, C, D
  W = (1 - gamma^2) T(z),  T(t) = 2t/(1-t^2)
  E1  (1-alpha^2) T(x) + W = 2 alpha gamma
  E2  (1-beta^2)  T(y) + W = 2 beta gamma
  E3  W = (alpha + beta)(gamma - rho)
  E4  u^2 + v^2 = (gamma^2 + rho^2)^2,  s = (alpha - beta)(gamma - rho),
      u = 1 - gamma^2 - (1 - rho^2) cos4 x - s sin4 x,  v = -W - (1 - rho^2) sin4 x + s cos4 x
  NO  alpha beta <= rho (alpha + beta)
Goal: alpha^4 + beta^4 + gamma^4 + rho^4 < G4(x, y, z).

Boxes in (x, y, gamma, W), root [0,1]^3 x [0,2]. A leaf is closed by one of the checks of `check` below,
which are exactly the checks of `Malfatti.Apex.checkLeaf` (Modules/Comparison/Config/ApexCheck.lean).
Output: a token stream (preorder): split tokens d in {0,1,2,3} (bisect coordinate d), leaf tokens with a tag
and witnesses. `gen4042_lean.py` encodes the tree for Lean; run directly, this file only builds the tree.
"""
import math
import sys
from fractions import Fraction as Fr

K = 20                      # witness precision 2^-K
ONE = Fr(1)
CANDS = [(1,1,1),(2,1,0),(2,0,1),(1,2,0),(0,2,1),(1,0,2),(0,1,2),(3,0,0),(0,3,0),(0,0,3)]

def T(t): return 2*t/(1-t*t)
def cos4(t): return ((1-t*t)**2-4*t*t)/(1+t*t)**2
def chainSum(t, n):
    s = Fr(0); p = t**4; q = p
    for j in range(n):
        s += q; q *= p
    return s

def imul(a, b):
    p = (a[0]*b[0], a[0]*b[1], a[1]*b[0], a[1]*b[1])
    return (min(p), max(p))
def iadd(a, b): return (a[0]+b[0], a[1]+b[1])
def isub(a, b): return (a[0]-b[1], a[1]-b[0])
def absLo(a): return max(a[0], -a[1], Fr(0))
def absHi(a): return max(a[1], -a[0])

class Ctx:
    """Common enclosures for a box (all exact)."""

def common(b):
    x0,x1,y0,y1,g0,g1,W0,W1 = b
    c = Ctx()
    if (1+x1)*(1+y1) <= 2: return None
    c.zlo = (1-x1*y1)/(x1+y1)
    c.zhi = (1-x0*y0)/(x0+y0) if x0+y0 > 0 and 1-x0*y0 < x0+y0 else None
    c.TZlo = T(c.zlo)
    c.Wlo = max(W0, c.TZlo*(1-g1*g1))
    Whi = min(W1, 2*g1)
    if c.zhi is not None: Whi = min(Whi, T(c.zhi)*(1-g0*g0))
    c.Whi = Whi
    c.TXlo = T(x0); c.TXhi = T(x1) if x1 < 1 else None
    c.TYlo = T(y0); c.TYhi = T(y1) if y1 < 1 else None
    return c

def lo_ok(Tlo, Wlo, g1, w):   # w <= alpha certified
    return w == 0 or (0 <= w <= 1 and Tlo*(1-w*w) + Wlo - 2*w*g1 >= 0)
def hi_ok(Thi, Whi, g0, w):   # alpha <= w certified
    return w == 1 or (Thi is not None and 0 <= w <= 1 and Thi*(1-w*w) + Whi - 2*w*g0 <= 0)

def froot(Tv, W, g):
    Tv, W, g = float(Tv), float(W), float(g)
    if Tv == 0: return 1.0 if g == 0 else min(1.0, W/(2*g))
    return min(1.0, (-g + math.sqrt(g*g + Tv*(Tv+W)))/Tv)

def wit_lo(Tlo, Wlo, g1):
    if Wlo < 0: return Fr(0)
    r = froot(Tlo, Wlo, g1)
    k = max(0, math.floor(r*2**K) - 1)
    while k > 0 and not lo_ok(Tlo, Wlo, g1, Fr(k, 2**K)): k = max(0, k - 1 - k//1000)
    return Fr(k, 2**K)
def wit_hi(Thi, Whi, g0):
    if Thi is None: return ONE
    r = froot(Thi, Whi, g0)
    k = min(2**K, math.ceil(r*2**K) + 1)
    while k < 2**K and not hi_ok(Thi, Whi, g0, Fr(k, 2**K)): k = min(2**K, k + 1 + (2**K-k)//1000)
    return Fr(k, 2**K)

def derived(b, c, w):
    x0,x1,y0,y1,g0,g1,W0,W1 = b
    aLo, aHi, bLo, bHi = w
    d = Ctx()
    d.rhi = g1 - c.Wlo/(aHi+bHi) if aHi + bHi > 0 else ONE
    d.rhi = min(d.rhi, ONE)
    d.rlo = g0 - c.Whi/(aLo+bLo) if aLo + bLo > 0 else Fr(0)
    d.rlo = max(d.rlo, Fr(0))
    return d

def Glo(b, c, k):
    x0,x1,y0,y1 = b[:4]
    p, q, r = CANDS[k]
    return 1 + chainSum(x0, p) + chainSum(y0, q) + chainSum(c.zlo, r)

def Fints(b, c, d, w):
    x0,x1,y0,y1,g0,g1,W0,W1 = b
    aLo, aHi, bLo, bHi = w
    cc = (g0*g0, g1*g1); rr = (d.rlo**2, d.rhi**2)
    s = imul((aLo-bHi, aHi-bLo), (g0-d.rhi, g1-d.rlo))
    C4 = (cos4(x1), cos4(x0))
    S4 = (4*x0*(1-x1*x1)/(1+x1*x1)**2, min(ONE, 4*x1*(1-x0*x0)/(1+x0*x0)**2))
    onec = (1-cc[1], 1-cc[0]); oner = (1-rr[1], 1-rr[0])
    u = isub(isub(onec, imul(oner, C4)), imul(s, S4))
    v = iadd(isub((-c.Whi, -c.Wlo), imul(oner, S4)), imul(s, C4))
    return u, v

def check(b):
    """Return a leaf token (tag, data) or None.  Tags:
    0 infeas, 1 Wempty, 2 rho<0, 3 area (data: cand), 4 ab, 5 Fpos, 6 Fneg."""
    c = common(b)
    if c is None: return (0, ())
    if c.Wlo > c.Whi: return (1, ())
    g0, g1 = b[4], b[5]
    w = (wit_lo(c.TXlo, c.Wlo, g1), wit_hi(c.TXhi, c.Whi, g0),
         wit_lo(c.TYlo, c.Wlo, g1), wit_hi(c.TYhi, c.Whi, g0))
    assert lo_ok(c.TXlo, c.Wlo, g1, w[0]) and hi_ok(c.TXhi, c.Whi, g0, w[1])
    assert lo_ok(c.TYlo, c.Wlo, g1, w[2]) and hi_ok(c.TYhi, c.Whi, g0, w[3])
    d = derived(b, c, w)
    aLo, aHi, bLo, bHi = w
    if d.rhi < 0: return (2, w)
    area = aHi**4 + bHi**4 + g1**4 + d.rhi**4
    best = max(range(10), key=lambda k: Glo(b, c, k))
    if area < Glo(b, c, best): return (3, w + (best,))
    if d.rhi*(aHi+bHi) < aLo*bLo: return (4, w)
    u, v = Fints(b, c, d, w)
    if absLo(u)**2 + absLo(v)**2 > (g1*g1 + d.rhi**2)**2: return (5, w)
    if absHi(u)**2 + absHi(v)**2 < (g0*g0 + d.rlo**2)**2: return (6, w)
    return None

WEIGHTS = (1, 1, 2, Fr(1, 2))

def widths(b):
    x0,x1,y0,y1,g0,g1,W0,W1 = b
    c = common(b)
    wW = (min(W1, c.Whi) - max(W0, c.Wlo)) if c else (W1-W0)
    return [(x1-x0)*WEIGHTS[0], (y1-y0)*WEIGHTS[1], (g1-g0)*WEIGHTS[2], max(wW, Fr(0))*WEIGHTS[3]]

def split_dim(b):
    """Bisect the coordinate whose halves close most often (one-step lookahead), ties by weighted width."""
    w = widths(b)
    best = None
    for d in range(4):
        if w[d] == 0: continue
        b1, b2 = bisect(b, d)
        n = (check(b1) is not None) + (check(b2) is not None)
        key = (n, w[d])
        if best is None or key > best[0]: best = (key, d)
    return best[1]

def bisect(b, i):
    lo, hi = b[2*i], b[2*i+1]
    m = (lo+hi)/2
    b1 = list(b); b1[2*i+1] = m
    b2 = list(b); b2[2*i] = m
    return tuple(b1), tuple(b2)

def build(b, depth, maxdepth, out, stats):
    leaf = check(b)
    if leaf is not None:
        out.append(('L',) + leaf); stats[leaf[0]] = stats.get(leaf[0], 0) + 1
        return True
    if depth >= maxdepth:
        print('FAIL', [float(v) for v in b]); return False
    i = split_dim(b)
    out.append(('S', i))
    b1, b2 = bisect(b, i)
    return build(b1, depth+1, maxdepth, out, stats) and build(b2, depth+1, maxdepth, out, stats)

ROOT = (Fr(0), Fr(1), Fr(0), Fr(1), Fr(0), Fr(1), Fr(0), Fr(2))

if __name__ == '__main__':
    sys.setrecursionlimit(10000)
    out = []; stats = {}
    ok = build(ROOT, 0, int(sys.argv[1]) if len(sys.argv) > 1 else 40, out, stats)
    print('ok', ok, 'tokens', len(out), 'leaves', sum(stats.values()), stats)


# ---------------------------------------------------------------------------------------------------------
# Encoding for Lean (`Malfatti.Apex.run`): split d -> d; leaf -> 4 + tag + 8 (k + 16 (a + 2^21 (a' + 2^21 (c +
# 2^21 c')))) with witnesses a/2^20 etc.; external leaf (a box proved in another file) -> 11.

def enc_leaf(tok):
    _, tag, data = tok[0], tok[1], tok[2]
    if tag in (0, 1): k, w = 0, (0, 0, 0, 0)
    elif tag == 3: k, w = data[4], data[:4]
    else: k, w = 0, data[:4]
    nums = []
    for v in w:
        v = Fr(v) * 2**K
        assert v.denominator == 1 and 0 <= v <= 2**K
        nums.append(int(v))
    a, a2, c, c2 = nums
    return 4 + tag + 8*(k + 16*(a + 2**21*(a2 + 2**21*(c + 2**21*c2))))

def build_tree(b, depth, maxdepth):
    """Tree: ('L', code) or ('S', d, left, right, size)."""
    leaf = check(b)
    if leaf is not None:
        return ('L', enc_leaf(('L',) + leaf))
    if depth >= maxdepth: raise RuntimeError('fail at %s' % [float(v) for v in b])
    i = split_dim(b)
    b1, b2 = bisect(b, i)
    return ('S', i, build_tree(b1, depth+1, maxdepth), build_tree(b2, depth+1, maxdepth))

def size(t):
    return 1 if t[0] == 'L' else 1 + size(t[2]) + size(t[3])

def flatten(t, out):
    if t[0] == 'L': out.append(t[1])
    else:
        out.append(t[1]); flatten(t[2], out); flatten(t[3], out)
    return out

def cut(t, b, limit, top, parts):
    """Top-level stream with external leaves (11) for subtrees of size <= limit."""
    if t[0] == 'L' or size(t) <= limit:
        parts.append((b, flatten(t, []))); top.append(11); return
    top.append(t[1])
    b1, b2 = bisect(b, t[1])
    cut(t[2], b1, limit, top, parts); cut(t[3], b2, limit, top, parts)

# --- an independent replay of the Lean runner on the encoded stream ------------------------------------
def decode(n):
    m = n - 4
    tag = m % 8; m //= 8
    k = m % 16; m //= 16
    ws = []
    for _ in range(3):
        ws.append(Fr(m % 2**21, 2**K)); m //= 2**21
    ws.append(Fr(m, 2**K))
    return tag, k, ws

def replay(b, toks, pos, ext):
    t = toks[pos]
    if t < 4:
        b1, b2 = bisect(b, t)
        pos = replay(b1, toks, pos+1, ext)
        return replay(b2, toks, pos, ext)
    if t == 11:
        assert b in ext; return pos + 1
    tag, k, ws = decode(t)
    ok = leaf_ok(b, tag, k, ws)
    assert ok, (b, tag)
    return pos + 1

def leaf_ok(b, tag, k, ws):
    if tag == 0: return (1+b[1])*(1+b[3]) <= 2
    c = common(b)
    assert c is not None
    if tag == 1: return c.Wlo > c.Whi
    g0, g1 = b[4], b[5]
    aLo, aHi, bLo, bHi = ws
    ok = (lo_ok(c.TXlo, c.Wlo, g1, aLo) and hi_ok(c.TXhi, c.Whi, g0, aHi) and
          lo_ok(c.TYlo, c.Wlo, g1, bLo) and hi_ok(c.TYhi, c.Whi, g0, bHi))
    if not ok: return False
    d = derived(b, c, ws)
    if tag == 2: return d.rhi < 0
    if tag == 3: return aHi**4 + bHi**4 + g1**4 + d.rhi**4 < Glo(b, c, k)
    if tag == 4: return d.rhi*(aHi+bHi) < aLo*bLo
    u, v = Fints(b, c, d, ws)
    if tag == 5: return absLo(u)**2 + absLo(v)**2 > (g1*g1 + d.rhi**2)**2
    return absHi(u)**2 + absHi(v)**2 < (g0*g0 + d.rlo**2)**2

def qlit(q):
    q = Fr(q)
    return '(%d : ℚ)' % q.numerator if q.denominator == 1 else '((%d : ℚ) / %d)' % (q.numerator, q.denominator)

def box_lit(b):
    return '⟨' + ', '.join(qlit(v) for v in b) + '⟩'
