"""All triangulations of the outer triangle with n inner nodes: a copy of lean/Modules/General/Search.lean and Compile.lean.

Nodes 0, 1, 2 are the sides, 3, 4, ... the discs. A dart (u, v) is mapped to the third node of the face on its left.
The names and the order of the faces must be the same as in Lean, because Lean looks up the graphs in the list that
is generated here.
"""
OUT = {(1, 0), (2, 1), (0, 2)}


START = (0, [], [(0, 1), (1, 2), (2, 0)])    # number of discs found, known faces (newest first), open darts


def steps(n, state):
    """The states after one step of the search."""
    k, th, todo = state
    (u, v), rest = todo[0], todo[1:]
    third = {(a, b): c for a, b, c in th}
    free = lambda t, d: d not in OUT and d not in t
    for w in range(min(k + 4, n + 3)):
        if w in (u, v) or not free(third, (v, w)) or not free(third, (w, u)):
            continue
        th2 = [(u, v, w), (v, w, u), (w, u, v)] + th
        t2 = {(a, b): c for a, b, c in th2}
        todo2 = [d for d in [(w, v), (u, w)] + rest if free(t2, d)]
        if len(th2) + len(todo2) <= 6 * n + 3:
            yield k + 1 if w == k + 3 else k, th2, todo2


def cut(n, d, state=START):
    """The states after d steps (or at the end, if it comes earlier)."""
    if d == 0 or not state[2]:
        return [state]
    return [s for t in steps(n, state) for s in cut(n, d - 1, t)]


def finish(n, state):
    """(number of states, leaves as lists of (u, v, w)) of the search from this state."""
    if not state[2]:
        return 1, [state[1]] if state[0] == n else []
    size, leaves = 1, []
    for t in steps(n, state):
        s, l = finish(n, t)
        size, leaves = size + s, leaves + l
    return size, leaves


def search(n):
    """All triangulations, in the order of the search."""
    return finish(n, START)[1]


def pieces(n, limit=500):
    """(depth, list of (first state, number of states, number of graphs that need a certificate)). The states of
    `cut n depth` are grouped so that the search from the states of a piece has about `limit` states in all."""
    depth, out, size, first, g = n + 2, [], 0, 0, 0
    states = cut(n, depth)
    for i, state in enumerate(states):
        s, leaves = finish(n, state)
        size, g = size + s, g + sum(not stacked(n, th) for th in leaves)
        if size >= limit or i == len(states) - 1:
            out.append((first, i + 1 - first, g))
            size, first, g = 0, i + 1, 0
    return depth, out


def stacked(n, th):
    """All discs are found by filling gaps between three touching nodes, one after the other."""
    darts = {(a, b) for a, b, _ in th}

    def fill(f, x, y, z, opp):
        if f == 0:
            return []
        for d in range(3, n + 3):
            if d != opp and (x, d) in darts and (y, d) in darts and (z, d) in darts:
                return [d] + fill(f - 1, x, y, d, z) + fill(f - 1, y, z, d, x) + fill(f - 1, z, x, d, y)
        return []

    return set(fill(n, 0, 1, 2, 0)) == set(range(3, n + 3))


def rot_min(t):
    i = t.index(min(t))
    return t[i:] + t[:i]


def compile_graph(n, th):
    """(nodes, chain) of the graph: node (x, [(y, c), ...], [corner, ...])."""
    tris = [t for t in th if t[0] >= 3 and t[0] < t[1] and t[0] < t[2]]
    nodes = []
    for x in range(n):
        inc, cor = [], []
        for t in th:
            if t[0] != x + 3:
                continue
            _, a, b = t
            if a >= 3 and b >= 3:
                inc.append((n + tris.index(rot_min(t)), 2))
            elif a >= 3 or b >= 3:
                inc.append((max(a, b) - 3, 1))
            else:
                cor.append(3 - a - b)
        nodes.append((x, inc, cor))
    for i, t in enumerate(tris):
        nodes.append((n + i, [(v - 3, 2) for v in t], []))
    third = {(a, b): c for a, b, c in th}
    chain, v = [], third[2, 0]
    while v != 1:
        chain.append(v - 3)
        v = third[2, v]
    return nodes, chain


def incircle(n, th):
    """The disc that touches all three sides, or None."""
    darts = {(a, b) for a, b, _ in th}
    return next((v - 3 for v in range(3, n + 3) if all((v, s) in darts for s in range(3))), None)


def graphs(n):
    """The graphs that need a certificate, with their incircle."""
    return [(compile_graph(n, th), incircle(n, th)) for th in search(n) if not stacked(n, th)]


if __name__ == "__main__":
    for n in range(1, 7):
        s = search(n)
        print(n, len(s), sum(stacked(n, t) for t in s))
