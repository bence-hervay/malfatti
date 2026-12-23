"""Exact copy of the certificate checker lean/Modules/General/Checker.lean, with the same names and the same arithmetic."""
from gen_tables import ATAB, ETAB

W, S = 24 << 20, 1 << 16
OFF = 7 * S                                   # labels are stored as label + OFF
ROOT = ((4 << 20,) * 3, (6 << 20, 6 << 20, 0), (6 << 20, 3 << 20, 3 << 20))
sub = lambda a, b: max(a - b, 0)              # subtraction of natural numbers
spread = lambda t: 2 * (max(t) - min(t))


def atab(z):
    j, d = divmod(z, 512)
    return ATAB[j] * (512 - d) + ATAB[j + 1] * d


def etab(y):
    j, d = divmod(y, 512)
    return ETAB[j] * (512 - d) + ETAB[j + 1] * d


expU = lambda y: etab(y) + 512
expL = lambda y: sub(etab(y), etab(y) // 65536 + 1024)
expErr = lambda y: max(map(expU, y)) * spread(y) ** 2 // 2 ** 37 + 1


def node_values(q, lab, nd):
    """angle sums at the three vertices, and the error bound"""
    x, inc, cor = nd
    err, sums = 0, [1024 * sum(q[k][X] for X in cor) for k in range(3)]
    for y, c in inc:
        z = [c * lab[k][y] + 16 * S - c * lab[k][x] for k in range(3)]
        for k in range(3):
            sums[k] += atab(z[k])
        err += spread(z) ** 2
    return sums, 512 * (17 * len(inc) + err // 68628 + 1)


def node_sup(q, lab, nd):
    s, e = node_values(q, lab, nd)
    return all(x + e < 512 * W for x in s)


def node_sub(q, lab, nd):
    s, e = node_values(q, lab, nd)
    return all(512 * W + e < x for x in s)


lam_hi = lambda qX, l: atab(sub(16 * S, l)) + 8704 <= 512 * qX
lam_lo = lambda qX, l: l < 2 ** 18 and (l <= 3 or 512 * qX + 8704 <= atab(sub(16 * S, l - 3)))
g_ok = lambda l, g: g < 2 ** 18 and 2 ** 33 + expU(28 * S - sub(l, 3)) <= expL(28 * S + g)


def code_log(lam, g, c):
    if c == 0:
        return [0] * 3
    X, kind, j = (c - 1) % 3, (c - 1) // 3 % 3, (c - 1) // 9 + 1
    return [j * lam[k][X] + (g[k][X] if kind else 0) for k in range(3)]


def code_ok(q, lam, g, c):
    if c == 0:
        return True
    X, kind = (c - 1) % 3, (c - 1) // 3 % 3
    return all(l <= 7 * S for l in code_log(lam, g, c)) and all(
        lam_hi(q[k][X], lam[k][X]) and (kind == 0 or lam_lo(q[k][X], lam[k][X]) and g_ok(lam[k][X], g[k][X]))
        for k in range(3))


def area_ok(n, sup, lam, g, codes):
    y = [[28 * S - 4 * l for l in code_log(lam, g, c)] for c in codes]
    e = sum(map(expErr, y))
    return all(sum(expU(4 * sup[k][v]) for v in range(n)) + e < sum(expL(t[k]) for t in y) for k in range(3))


def corner_ok(q, lam, lab, v, X, d):
    y = [2 * lab[k][v] + 14 * S for k in range(3)]
    t = [sub(expL(28 * S + sub(lam[k][X], 3)), expU(28 * S - sub(lam[k][X], 3))) for k in range(3)]
    err = 2 ** 25 * expErr(y) + 2 + max(d) * spread([q[k][X] for k in range(3)]) ** 2 // 7372 + spread(d) * spread(t) // 16
    return all(lam_lo(q[k][X], lam[k][X]) and 2 ** 58 + err <= 2 ** 25 * expL(y[k]) + d[k] * t[k] for k in range(3))


def length_ok(q, chain, lam, mask, lab, dA, dB):
    B, A = chain[0], chain[-1]
    if A in mask or B in mask or not corner_ok(q, lam, lab, A, 0, dA) or not corner_ok(q, lam, lab, B, 1, dB):
        return False
    y = [[lab[k][a] + lab[k][b] + 14 * S for k in range(3)] for a, b in zip(chain, chain[1:]) if a not in mask and b not in mask]
    e = sum(map(expErr, y))
    return all(256 * (dA[k] + dB[k]) + e <= sum(expL(t[k]) for t in y) for k in range(3))


def cell_ok(G, n, q, c):
    """c: dict with v0, sup, lam, g, codes, and sub = None or (mask, labels, dA, dB). Returns '' or the failing part."""
    nodes, chain = G
    fields = [c["sup"], c["lam"], c["g"]] + ([c["sub"][1]] if c["sub"] else [])
    if any(not 0 <= x < 2 ** 19 for f in fields for r in f for x in r):
        return "range"
    if not all(nd[0] == c["v0"] or node_sup(q, c["sup"], nd) for nd in nodes):
        return "sup"
    if c["sub"] is None:
        if c["v0"] >= n or any(c["sup"][k][c["v0"]] < OFF for k in range(3)):
            return "anchor"
    else:
        mask, lab, dA, dB = c["sub"]
        if c["v0"] in mask or any(lab[k][c["v0"]] > c["sup"][k][c["v0"]] for k in range(3)):
            return "anchor"
        for x, inc, cor in nodes:
            if x != c["v0"] and x not in mask and not node_sub(q, lab, (x, [p for p in inc if p[0] not in mask], cor)):
                return "sub"
        if not all(0 <= x < 2 ** 32 for x in dA + dB) or not length_ok(q, chain, c["lam"], mask, lab, dA, dB):
            return "length"
    cs = c["codes"]
    if len(cs) != n or any(a <= b for a, b in zip(cs, cs[1:])) or not all(code_ok(q, c["lam"], c["g"], x) for x in cs):
        return "codes"
    return "" if area_ok(n, c["sup"], c["lam"], c["g"], cs) else "area"
