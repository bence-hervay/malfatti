"""Certificates: every packing with a given (non-stacked) contact graph loses against n discs of the Apollonian gasket.

The triangle of shapes phi_0 >= phi_1 >= phi_2 is bisected until each cell has a certificate in the sense of checker.py.
Floating point is only used to find the certificates; checker.py and, independently, Lean verify them exactly.

Units in this file: labels are log(sqrt(radius)), angles are fractions of pi.
"""
import math
import numpy as np
import checker as C
from checker import S, W, OFF

PI = math.pi
TABLE = 2 * 17 / W                    # error of one table value, as a fraction of pi (bound in the checker + actual)
JENSEN = 1 / (32 * PI)                # interpolation error of arctan(exp z) / pi is range(z)^2 * JENSEN


def corner_data(q, cache={}):
    """(lam, g) for one angle q (units pi/W): upper bounds of -S log tan phi and S log(1 + tan phi)."""
    if q not in cache:
        if q == 0:
            cache[q] = (2 ** 19 - 1, 0)
        else:
            lam = max(0, math.ceil(-S * math.log(math.tan(PI * q / W))))
            while lam < 2 ** 19 - 1 and not C.lam_hi(q, lam):
                lam += 1
            g = math.ceil(S * math.log1p(math.exp(-max(lam - 3, 0) / S)))
            while g < 2 ** 18 and not C.g_ok(lam, g):
                g += 1
            cache[q] = (min(lam, 2 ** 19 - 1), g)
    return cache[q]


class Certifier:
    def __init__(self, n, G, incircle):
        self.n, self.G, self.incircle = n, G, incircle
        nodes, self.chain = G
        self.N = N = len(nodes)
        inc = [(x, y, c) for x, ps, _ in nodes for y, c in ps]
        self.x, self.y = np.array([t[0] for t in inc]), np.array([t[1] for t in inc])
        self.c = np.array([t[2] for t in inc], float)
        self.corners = np.zeros((N, 3))
        for x, _, cor in nodes:
            for X in cor:
                self.corners[x, X] += 2
        self.tris = [[p[0] for p in ps] for x, ps, _ in nodes if x >= n]
        self.corner_disc = [next(x for x in range(n) if self.corners[x, X]) for X in range(3)]
        self.side_pairs = [(x, y) for x, y, c in inc if c == 1 and x < y]
        self.solutions = {}

    # --- the equations ---

    def angle_sum(self, L):
        z = np.clip(self.c * (L[self.y] - L[self.x]), -50, 50)
        return np.bincount(self.x, np.arctan(np.exp(z)), self.N) / PI

    def solve(self, target, fixed, L):
        """Newton's method for angle_sum = target at the nodes that are not fixed."""
        L = L.copy()
        idx = np.array([k for k in range(self.N) if k not in fixed], int)
        if len(idx) == 0:
            return L, 0.0
        r = self.angle_sum(L) - target
        for _ in range(80):
            if np.abs(r[idx]).max() < 3e-13:
                break
            z = np.clip(self.c * (L[self.y] - L[self.x]), -50, 50)
            w = self.c / (2 * np.cosh(z)) / PI
            M = np.zeros((self.N, self.N))
            np.add.at(M, (self.x, self.y), w)
            np.add.at(M, (self.x, self.x), -w)
            try:
                d = -np.linalg.solve(M[np.ix_(idx, idx)], r[idx])
            except np.linalg.LinAlgError:
                return L, 9.0
            step, norm = min(1, 1.5 / max(np.abs(d).max(), 1e-300)), np.linalg.norm(r[idx])
            for _ in range(30):
                L2 = L.copy()
                L2[idx] += step * d
                r2 = self.angle_sum(L2) - target
                if np.linalg.norm(r2[idx]) < norm * (1 - 1e-4 * step) or norm < 1e-11:
                    break
                step /= 2
            L, r = L2, r2
        return L, np.abs(r[idx]).max()

    def solution(self, q):
        """The labels of the packing with this contact graph (in general not realised by discs in a triangle)."""
        if q not in self.solutions:
            phi = np.maximum(np.array(q, float) / W, 2e-4)
            phi *= 0.5 / phi.sum()
            v0 = self.corner_disc[0] if self.incircle is None else self.incircle
            L, res = self.solve(1 - self.corners @ phi, {v0}, np.zeros(self.N))
            if self.incircle is None:             # scale to the perimeter of the triangle
                t = np.tan(PI * phi)
                cot = 2 / np.maximum(1 / t - t, 1e-12)
                r = np.exp(2 * L)
                p = 2 * sum(r[self.corner_disc[X]] * cot[X] for X in range(3))
                p += sum(2 * math.sqrt(r[a] * r[b]) for a, b in self.side_pairs)
                L = L + 0.5 * math.log(2 * cot.sum() / p)
            self.solutions[q] = L, res
        return self.solutions[q]

    # --- super- and sub-solutions ---

    def field(self, start, target, sign, frozen, v0, rounding):
        """Labels at the three vertices with angle sums target -+ (error bound of the checker)."""
        X, E = start.copy(), 0
        skip = np.array([y in frozen for y in self.y]) if sign > 0 else np.zeros(len(self.y), bool)
        if sign > 0:
            for x in frozen:
                X[:, x] = -60                     # removes the node from the angle sums
        base = X.copy()
        for _ in range(3):
            z = self.c * (X[:, self.y] - X[:, self.x])
            e = np.where(skip, 0, TABLE + np.ptp(z, axis=0) ** 2 * JENSEN)
            E = np.maximum(E, np.bincount(self.x, e, self.N) + 1 / W)
            rows = [self.solve(target[k] + sign * (1.002 * E + rounding), {v0} | frozen, base[k]) for k in range(3)]
            X = np.array([r[0] for r in rows])
            if max(r[1] for r in rows) > 1e-9:
                return X, False
        return X, True

    def split_length(self, qs, lam, sub, pairs, shift):
        """The length inequality on side 2. Returns the least shifts of the labels for which it can be satisfied, and the
        two summands dA, dB (at the shifted labels)."""
        ends = (self.corner_disc[0], self.corner_disc[1])
        X, Q = sub + shift[:, None], np.array(qs, float) / W
        sinh = np.array([[math.sinh(max(lam[k][i] - 3, 0) / S) for i in (0, 1)] for k in range(3)])
        pos = sinh > 1e-6
        R = np.exp(2 * X[:, ends])
        total = np.array([2 * sum(math.exp(X[k, a] + X[k, b]) for a, b in pairs) for k in range(3)])
        err_total = sum(math.exp((X[:, a] + X[:, b]).max()) * np.ptp(X[:, a] + X[:, b]) ** 2 / 4 for a, b in pairs)
        err_total += 5e-5 * len(pairs)
        d = np.where(pos, (1 - R) / np.where(pos, sinh, 1), np.nan)
        for i in (0, 1):                          # limit value where the angle is 0
            d[~pos[:, i], i] = d[pos[:, i], i].mean() if pos[:, i].any() else total.mean() / 2
        need = d = np.maximum(d, 0)
        R0, total0, out = np.exp(2 * sub[:, ends]), total * np.exp(-2 * shift), np.zeros(3)
        for _ in range(4):                        # the errors depend on the split itself
            e = [1.05 * (R[:, i].max() * (2 * np.ptp(X[:, ends[i]])) ** 2 / 8 + np.ptp(d[:, i]) * np.ptp(sinh[:, i]) / 3
                         + d[:, i].max() * 20 * np.ptp(Q[:, i]) ** 2) + 5e-5 for i in (0, 1)]
            d = np.zeros((3, 2))
            for k in range(3):
                num, den, low = err_total, total0[k], 0.0
                for i in (0, 1):
                    if pos[k, i]:
                        num, den = num + (1 + e[i]) / sinh[k, i], den + R0[k, i] / sinh[k, i]
                    else:
                        num, low = num + need[k, i] * 0.9, max(low, (1 + e[i]) / R0[k, i])
                out[k] = 0.5 * math.log(max(low, num / den))
                least = [(1 + e[i] - R[k, i]) / sinh[k, i] if pos[k, i] else 0.0 for i in (0, 1)]
                have = total[k] - err_total
                if pos[k].all():
                    w = [e[i] / sinh[k, i] for i in (0, 1)]
                    d[k] = [least[i] + (have - sum(least)) * w[i] / sum(w) for i in (0, 1)]
                elif pos[k].any():
                    i = 0 if pos[k, 0] else 1
                    d[k, i], d[k, 1 - i] = least[i], have - least[i]
                else:
                    d[k] = need[k] * (have / need[k].sum()) if need[k].sum() > 1e-9 else [have / 2] * 2
            d = np.maximum(d, 0)
            excess = np.maximum(d.sum(1) - (total - err_total), 0)
            d[range(3), d.argmax(1)] -= excess
        return out, d

    # --- one cell ---

    def with_gaps(self, discs):
        """These discs and the gaps next to them."""
        return discs | {self.n + i for i, t in enumerate(self.tris) if discs & set(t)}

    def gasket(self, qs, data):
        """The n largest explicit gasket discs in this cell, by their numbers."""
        lam, g = data
        codes = [0]
        for X in range(3):
            if all(q[X] > 0 for q in qs):
                codes += [1 + 9 * j + 3 * kind + X for j in range(self.n) for kind in range(3)]
        codes = [c for c in codes if max(C.code_log(lam, g, c)) <= 7 * S]
        codes.sort(key=lambda c: sum(C.code_log(lam, g, c)))
        return sorted(codes[:self.n], reverse=True)

    def cell(self, qs):
        """A certificate for the cell with the vertices qs, or None."""
        n, N = self.n, self.N
        sols = [self.solution(q) for q in qs]
        if max(s[1] for s in sols) > 1e-9:
            return None
        U, Q = np.array([s[0] for s in sols]), np.array(qs, float) / W
        lam = [[corner_data(q[X])[0] for X in range(3)] for q in qs]
        g = [[corner_data(q[X])[1] for X in range(3)] for q in qs]
        # discs whose size changes too much in the cell, and tiny discs, get a constant upper bound and no lower bound
        frozen = {x for x in range(n) if np.ptp(U[:, x]) > 0.5 or U[:, x].min() < -6.9}
        for x in frozen:
            U[:, x] = max(U[:, x].max() + 0.01, -6.9)
        for i, t in enumerate(self.tris):
            if frozen & set(t):
                r = np.exp(2 * U[:, t])
                U[:, n + i] = ((np.log(r).sum(1) - np.log(r.sum(1))) / 4).max()
        frozen = self.with_gaps(frozen)
        target = [1 - self.corners @ Q[k] for k in range(3)]
        rounding = 1.02 * np.bincount(self.x, self.c, N) / (2 * PI) / S + 3 / W * (np.bincount(self.x, minlength=N) + 1)
        codes = self.gasket(qs, (lam, g))
        if len(codes) < n:
            return None
        if self.incircle is not None:
            anchors = [self.incircle]
        else:
            anchors = [x for x in range(n) if x not in frozen]
        best = None
        for v0 in anchors:
            if v0 in frozen:
                continue
            low = mask = pairs = None
            if self.incircle is None:
                # without the discs in `mask` some others may have no lower bound either: leave them out, too
                mask, more, needed = frozen, {v0}, {v0, self.corner_disc[0], self.corner_disc[1]}
                while more and not mask & needed:
                    low, ok = self.field(U, target, 1, mask, v0, rounding)
                    more = {x for x in range(n) if x not in mask and low[:, x].min() < -6.9}
                    mask = self.with_gaps(mask | more)
                if mask & needed or not ok:
                    continue
                pairs = [(a, b) for a, b in zip(self.chain, self.chain[1:]) if a not in mask and b not in mask]
                shift = np.zeros(3)
                for _ in range(4):
                    shift = self.split_length(qs, lam, low, pairs, shift)[0]
                low = np.round((low + (shift + 1.5 / S)[:, None]) * S)
            anchor = np.zeros(3) if low is None else low[:, v0] / S
            start = U - U[:, [v0]] + anchor[:, None]
            if frozen:
                L, fixed = start.max(0), {v0}
                L[v0] = anchor.max()
                while True:                       # labels below the range of the checker are raised, the others adapt
                    L, res = self.solve(np.min(target, axis=0) - rounding - 1e-4, fixed, L)
                    small = {x for x in frozen if x not in fixed and L[x] < -6.99}
                    if not small:
                        break
                    fixed |= small
                    L[list(small)] = -6.99
                if res > 1e-9:
                    continue
                start[:, list(frozen)] = L[list(frozen)]
            up, ok = self.field(start, target, -1, frozen, v0, rounding)
            area = np.exp(4 * up[:, :n]).sum(1).max()
            if ok and (best is None or area < best[0]):
                best = area, v0, np.round(up * S), low, mask, pairs
        if best is None:
            return None
        _, v0, up, low, mask, pairs = best
        ints = lambda A: [[max(int(x), -OFF) + OFF for x in row] for row in A]
        cert = dict(v0=v0, sup=ints(up), lam=lam, g=g, codes=codes, sub=None)
        if low is not None:
            for x in mask:
                low[:, x] = -OFF
            d = self.split_length(qs, lam, low / S, pairs, np.zeros(3))[1]
            d = [[int(x * 2 ** 24) for x in d[:, i]] for i in (0, 1)]
            cert["sub"] = (mask, ints(low), d[0], d[1])
        return None if C.cell_ok(self.G, n, qs, cert) else cert

    def tree(self, qs=C.ROOT, depth=24):
        """('leaf', cell) or ('split', e, left, right), as in Lean; raises if the depth is not sufficient."""
        cert = self.cell(qs)
        if cert:
            return "leaf", cert
        if depth == 0:
            raise RuntimeError(f"no certificate at {qs}")
        a, b, c = qs
        edge = lambda p, q: sum((x - y) ** 2 for x, y in zip(p, q))
        e = max(range(3), key=lambda e: [edge(b, c), edge(a, c), edge(a, b)][e])
        mid = lambda p, q: tuple((x + y) // 2 for x, y in zip(p, q))
        l, r = [((a, b, mid(b, c)), (a, mid(b, c), c)), ((a, b, mid(a, c)), (mid(a, c), b, c)),
                ((a, mid(a, b), c), (mid(a, b), b, c))][e]
        return "split", e, self.tree(l, depth - 1), self.tree(r, depth - 1)


def count(t):
    return 1 if t[0] == "leaf" else count(t[2]) + count(t[3])


if __name__ == "__main__":
    import sys, time
    from triangulations import graphs
    n, start, step = int(sys.argv[1]), int(sys.argv[2]) if len(sys.argv) > 2 else 0, int(sys.argv[3]) if len(sys.argv) > 3 else 1
    t0, total = time.time(), 0
    for i, (G, inc) in list(enumerate(graphs(n)))[start::step]:
        m = count(Certifier(n, G, inc).tree())
        total += m
        if n < 5 or m > 200:
            print(i, m, flush=True)
    print("cells", total, "seconds", round(time.time() - t0, 1))
