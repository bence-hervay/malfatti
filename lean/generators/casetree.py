"""Generate the certificate table of the n = 4 case tree (Modules/CaseTree/CertTable.lean).

For every pattern with sorted side masks s0 <= s1 <= s2 <= s3 < 8 and any six disc-pair booleans that passes
the rigidity counts (`Pat.adm`), find a certificate (tag, a, b, c, d, X, k, Y) such that `checkCert` holds.
The checks below are a literal transcription of Modules/CaseTree/Pattern.lean (keep them in sync).
The table is emitted as a binary decision tree on the bits of `Pat.key`.

Usage: python casetree.py [--out LEAN_PROJECT]   (writes LEAN_PROJECT/Modules/CaseTree/CertTable.lean;
default: the Lean project this script lives in)
"""
import argparse
import itertools
import os
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
F4 = range(4)
F3 = range(3)


class Pat:
    def __init__(self, s, e):
        self.s = list(s)      # masks s0..s3
        self.e = list(e)      # e01 e02 e03 e12 e13 e23

    def sd(self, i, k):
        return bool(self.s[i] >> (k % 3) & 1)

    def ad(self, i, j):
        idx = {(0, 1): 0, (0, 2): 1, (0, 3): 2, (1, 2): 3, (1, 3): 4, (2, 3): 5}
        if i == j:
            return False
        return self.e[idx[tuple(sorted((i, j)))]]

    def nsides(self, i):
        return sum(self.sd(i, k) for k in F3)

    def adm(self):
        if sum(self.nsides(i) == 3 for i in F4) > 1:
            return False
        for m in range(1, 16):
            K = [i for i in F4 if m >> i & 1]
            sK = sum(self.nsides(i) for i in K)
            dK = sum(1 for i, j in itertools.combinations(F4, 2) if (i in K or j in K) and self.ad(i, j))
            if 3 * len(K) > sK + dK:
                return False
        return True

    def atC(self, i, X):
        return self.sd(i, X + 1) and self.sd(i, X + 2)

    def corner(self, i, X):
        return self.atC(i, X) and not self.sd(i, X)

    def inc(self, i):
        return self.sd(i, 0) and self.sd(i, 1) and self.sd(i, 2)

    def other(self, i, k):
        return self.sd(i, k + 1) or self.sd(i, k + 2)

    def key(self):
        s, e = self.s, self.e
        return (s[0] + 8 * s[1] + 64 * s[2] + 512 * s[3]
                + 4096 * (e[0] + 2 * e[1] + 4 * e[2] + 8 * e[3] + 16 * e[4] + 32 * e[5]))


def dist4(a, b, c, d):
    return len({a, b, c, d}) == 4


def sideAt(X, k):
    return k == (X + 1) % 3 or k == (X + 2) % 3


def chkINT(p):
    return all(p.e) and all(any(p.sd(i, k) for k in F3) for i in F4)


def validCones(p, I, c):
    if not all(j == I or not p.sd(j, c[j]) for j in F4):
        return False
    return all(j == I or l == I or not p.ad(j, l) or c[j] == c[l] for j in F4 for l in F4)


def chkCONE(p, I):
    return p.inc(I) and not any(validCones(p, I, c) for c in itertools.product(F3, repeat=4))


def reach(p, s, u, v, X):
    return ((p.ad(s, u) and (p.sd(u, X) or (p.ad(u, v) and p.sd(v, X))))
            or (p.ad(s, v) and (p.sd(v, X) or (p.ad(v, u) and p.sd(u, X)))))


def chkPATH(p, a, b, u, v, X):
    return dist4(a, b, u, v) and p.corner(a, X) and p.corner(b, X) and reach(p, a, u, v, X) and reach(p, b, u, v, X)


def chkROW3(p, a, b, c, v, k):
    def ok(m):
        return p.other(m, k) or (p.ad(v, m) and p.other(v, k))
    return (dist4(a, b, c, v) and p.ad(a, b) and p.ad(a, c) and p.ad(b, c) and p.sd(a, k) and p.sd(b, k)
            and p.sd(c, k) and ok(a) and ok(b) and ok(c))


def malf(p, m0, m1, m2):
    return (p.atC(m0, 0) and p.atC(m1, 1) and p.atC(m2, 2) and p.ad(m0, m1) and p.ad(m1, m2)
            and p.ad(m2, m0))


def chkMALF(p, m0, m1, m2, w, X):
    return dist4(m0, m1, m2, w) and malf(p, m0, m1, m2) and p.sd(w, X) and p.ad(w, [m0, m1, m2][X])


def chainOne(p, I, P, X):
    return p.inc(I) and p.atC(P, X) and p.ad(P, I)


def gapAt(p, I, P, Q, k):
    return p.sd(Q, k) and p.ad(Q, I) and p.ad(Q, P)


def chkGAPU(p, I, P, u, w, X, k):
    return dist4(I, P, u, w) and sideAt(X, k) and chainOne(p, I, P, X) and gapAt(p, I, P, u, k) and gapAt(p, I, P, w, k)


def chkCYC(p, a, b, c, d, X):
    return (dist4(a, b, c, d) and all(p.atC(i, X) for i in (a, b, c, d)) and p.ad(a, b) and p.ad(b, c)
            and p.ad(c, d) and p.ad(d, a))


def chkCHAIN(p, I, a, b, c):
    return dist4(I, a, b, c) and p.inc(I) and p.nsides(a) == 2 and p.nsides(b) == 2 and p.nsides(c) == 2


def chk4001(p, I, P, Q, D, X, k):
    return (dist4(I, P, Q, D) and sideAt(X, k) and chainOne(p, I, P, X) and gapAt(p, I, P, Q, k)
            and p.sd(D, k) and p.ad(D, P) and p.ad(D, Q))


def chk4005(p, I, P, Q, D, X, k):
    return (dist4(I, P, Q, D) and sideAt(X, k) and chainOne(p, I, P, X) and gapAt(p, I, P, Q, k)
            and p.sd(D, k) and p.ad(D, I) and p.ad(D, Q))


def chk4006(p, I, P, Q, D, X, k):
    return (dist4(I, P, Q, D) and sideAt(X, k) and chainOne(p, I, P, X) and gapAt(p, I, P, Q, k)
            and p.ad(D, I) and p.ad(D, P) and p.ad(D, Q))


def chk4007(p, I, P, Q, Q2, X):
    return (dist4(I, P, Q, Q2) and chainOne(p, I, P, X) and gapAt(p, I, P, Q, (X + 1) % 3)
            and gapAt(p, I, P, Q2, (X + 2) % 3))


def chk4004(p, I, P, P2, Q, X, k):
    return (dist4(I, P, P2, Q) and sideAt(X, k) and chainOne(p, I, P, X) and p.atC(P2, X) and p.ad(P2, P)
            and gapAt(p, I, P, Q, k))


def chk4002(p, I, P, P2, D, X, k):
    return (dist4(I, P, P2, D) and sideAt(X, k) and chainOne(p, I, P, X) and p.atC(P2, X) and p.ad(P2, P)
            and p.sd(D, k) and p.ad(D, P) and p.ad(D, P2))


def chk4008(p, I, P, Q, C, X, k, Y):
    return (dist4(I, P, Q, C) and sideAt(X, k) and X != Y and chainOne(p, I, P, X) and gapAt(p, I, P, Q, k)
            and p.atC(C, Y) and p.ad(C, I))


def chk4012(p, I, C, E1, E2, X):
    return (dist4(I, C, E1, E2) and p.inc(I) and p.atC(C, X) and p.sd(E1, X + 1) and p.ad(E1, I)
            and p.ad(E1, C) and p.sd(E2, X + 2) and p.ad(E2, I) and p.ad(E2, C) and p.ad(E1, E2))


def chk4040(p, m0, m1, m2, d, X):
    return dist4(m0, m1, m2, d) and malf(p, m0, m1, m2) and p.atC(d, X) and p.ad(d, [m0, m1, m2][X])


def chk4041(p, m0, m1, m2, d, X):
    M = [m0, m1, m2]
    return (dist4(m0, m1, m2, d) and malf(p, m0, m1, m2) and p.sd(d, X + 1) and p.ad(d, M[X])
            and p.ad(d, M[(X + 2) % 3]))


def chk4043(p, m0, m1, m2, d):
    return dist4(m0, m1, m2, d) and malf(p, m0, m1, m2) and p.ad(d, m0) and p.ad(d, m1) and p.ad(d, m2)


def chk4042(p, A, B, C, D, X):
    return (dist4(A, B, C, D) and p.atC(A, X) and p.atC(B, (X + 1) % 3) and p.atC(C, (X + 2) % 3)
            and p.sd(D, X + 2) and p.ad(C, A) and p.ad(C, B) and p.ad(D, A) and p.ad(D, B) and p.ad(D, C))


def checkCert(p, c):
    tag, a, b, cc, d, X, k, Y = c
    f = {0: lambda: chkINT(p), 1: lambda: chkCONE(p, a), 2: lambda: chkPATH(p, a, b, cc, d, X),
         3: lambda: chkROW3(p, a, b, cc, d, k), 4: lambda: chkMALF(p, a, b, cc, d, X),
         5: lambda: chkGAPU(p, a, b, cc, d, X, k), 6: lambda: chkCYC(p, a, b, cc, d, X),
         7: lambda: chkCHAIN(p, a, b, cc, d), 8: lambda: chk4001(p, a, b, cc, d, X, k),
         9: lambda: chk4005(p, a, b, cc, d, X, k), 10: lambda: chk4006(p, a, b, cc, d, X, k),
         11: lambda: chk4007(p, a, b, cc, d, X), 12: lambda: chk4004(p, a, b, cc, d, X, k),
         13: lambda: chk4002(p, a, b, cc, d, X, k), 14: lambda: chk4008(p, a, b, cc, d, X, k, Y),
         15: lambda: chk4012(p, a, b, cc, d, X), 16: lambda: chk4040(p, a, b, cc, d, X),
         17: lambda: chk4041(p, a, b, cc, d, X), 18: lambda: chk4043(p, a, b, cc, d),
         19: lambda: chk4042(p, a, b, cc, d, X)}
    return f[tag]() if tag in f else False


TAGS = {0: "INT", 1: "CONE", 2: "PATH", 3: "ROW3", 4: "MALF", 5: "GAPU", 6: "CYC", 7: "CHAIN", 8: "4001",
        9: "4005", 10: "4006", 11: "4007", 12: "4004", 13: "4002", 14: "4008", 15: "4012", 16: "4040",
        17: "4041", 18: "4043", 19: "4042"}
# search order: compare leaves first, the expensive CONE test last
ORDER = [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 0, 2, 3, 4, 5, 6, 1]


def find_cert(p):
    for tag in ORDER:
        for perm in itertools.permutations(F4):
            for X in F3:
                for k in F3:
                    for Y in F3:
                        c = (tag, *perm, X, k, Y)
                        if checkCert(p, c):
                            return c
    return None


def sorted_patterns():
    """same order as `Classify.allOK`"""
    for s3 in range(8):
        for s2 in range(s3 + 1):
            for s1 in range(s2 + 1):
                for s0 in range(s1 + 1):
                    for e in itertools.product((False, True), repeat=6):
                        yield Pat((s0, s1, s2, s3), e)


def trie(items, bit):
    """items: list of (key, cert). Returns nested tuple tree."""
    certs = {c for _, c in items}
    if len(certs) == 1:
        return ("leaf", next(iter(certs)))
    ones = [(k, c) for k, c in items if k >> bit & 1]
    zeros = [(k, c) for k, c in items if not k >> bit & 1]
    if not ones:
        return trie(zeros, bit - 1)
    if not zeros:
        return trie(ones, bit - 1)
    return ("node", bit, trie(ones, bit - 1), trie(zeros, bit - 1))


def emit(t, indent):
    pad = "  " * indent
    if t[0] == "leaf":
        tag, a, b, c, d, X, k, Y = t[1]
        return f"{pad}⟨{tag}, {a}, {b}, {c}, {d}, {X}, {k}, {Y}⟩"
    _, bit, one, zero = t
    return (f"{pad}bif n.testBit {bit} then\n{emit(one, indent + 1)}\n{pad}else\n{emit(zero, indent + 1)}")


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--out", default=os.path.dirname(HERE), help="Lean project root (default: %(default)s)")
    out = os.path.join(ap.parse_args().out, "Modules", "CaseTree", "CertTable.lean")
    os.makedirs(os.path.dirname(out), exist_ok=True)
    items = []
    st = Counter()
    nadm = 0
    for p in sorted_patterns():
        if not p.adm():
            continue
        nadm += 1
        c = find_cert(p)
        assert c is not None, (p.s, p.e)
        items.append((p.key(), c))
        st[TAGS[c[0]]] += 1
    print("sorted admissible patterns:", nadm)
    for k in sorted(st, key=lambda k: -st[k]):
        print("  ", k, st[k])
    t = trie(items, 17)

    def size(t):
        return 1 if t[0] == "leaf" else 1 + size(t[2]) + size(t[3])
    print("trie nodes:", size(t))
    body = emit(t, 1)
    lean = f"""import Modules.CaseTree.Pattern

/-!
# The certificate table of the `n = 4` case tree (generated)

Generated by `generators/casetree.py`; do not edit by hand. For every pattern with sorted side
masks that passes the rigidity counts, `certTable p.key` names a leaf of the case tree and the discs and
corners it applies to. `Modules.CaseTree.Classify` checks every entry in the kernel. Statistics:
{nadm} admissible sorted patterns; {', '.join(f'{k} {v}' for k, v in sorted(st.items(), key=lambda kv: -kv[1]))}.
-/

namespace Malfatti

namespace Four

/-- The certificate of the pattern with key `n` (a decision tree on the bits of the key). -/
def certTable (n : ℕ) : Cert :=
{body}

end Four

end Malfatti
"""
    open(out, "w").write(lean)
    print("wrote", out)
