"""Contact graphs with 3n contacts: the triangulations of a triangle with n interior vertices.

Vertices 0, 1, 2 are the sides A, B, C and 3 + i is disc i. A packing of n discs with 3n contacts
(3 unknowns per disc, 3n tangency equations) whose contact graph, together with the three corners
(edges A-B, B-C, C-A), triangulates the triangle ABC is a *rigid* contact pattern. Every disc then
has at least 3 contacts.

Enumeration
    Every such triangulation with n >= 1 interior vertices has an interior vertex of degree 3, 4 or 5
    (the interior degrees sum to at most 6n - 3). Removing it and re-triangulating the hole gives a
    triangulation with n - 1 interior vertices, so all of them arise from those with n - 1 by
      (3) inserting a vertex in a face,
      (4) splitting an interior edge (the new vertex joins its ends and the two opposite vertices),
      (5) replacing two consecutive interior edges w-b, w-c at a vertex w by a vertex joined to the
          five vertices a, b, c, d, w of the three faces wab, wbc, wcd around them.
    (For (4) one of the two diagonals is always free, for (5) one of the five fans; both by planarity.)

Canonical form
    The faces of a triangulation are determined by its graph (they are its non-separating triangles),
    and with the sides labelled the outer triangle is fixed. Walking the faces breadth-first from the
    side edges, every step crosses an edge with at most one unseen face, so numbering the discs in
    order of discovery is canonical. The counts for n = 0..6 are 1, 1, 3, 13, 68, 399, 2530
    (OEIS A000260).

Contact types
    Up to relabelling the sides (S3) there are 1, 1, 1, 4, 16, 78, 457 classes for n = 0..6. For
    n = 1..4 a class is called a *contact type* and carries the label from the classification of
    contact patterns made while the Lean proof was developed: 1.01, 2.01; 3.01, 3.02, 3.03, 3.06;
    4.001-4.012, 4.040-4.043. That classification lists every pattern in which each disc is held by
    its contacts (14 for n = 3, 124 for n = 4), most of them with fewer than 3n contacts; the labels
    skipped here are those flexible patterns. `CONTACT_TYPES` gives each type a representative
    contact pattern (the one the Lean docstrings write out)
    and a one-line description; `contact_classes(n)` matches them to the triangulations and sorts
    the classes by label. For n >= 5 the classes have no label and are sorted by their disc roles.

    Patterns are written "0:AB 1:ABC 2:A / 01,02,12": disc 0 touches sides A and B, disc 1 all three,
    disc 2 side A ("-" for no side); after the slash the pairs of touching discs.
    Words in the descriptions: I is the incircle (touches the three sides); a corner disc touches the
    two sides at a corner; a chain is a row of corner discs in one corner, each touching the next;
    a gap disc touches a side and two discs that touch each other and that side; the Malfatti triple
    is one corner disc in each corner, each touching the other two.
"""

from __future__ import annotations

import itertools
from collections import deque
from dataclasses import dataclass
from functools import cache, cached_property

from .shape import S3, SIDE_NAMES

Faces = tuple[tuple[int, int, int], ...]

# --------------------------------------------------------------------------- canonical form


def _edge_faces(faces):
    out = {}
    for f in faces:
        for e in itertools.combinations(sorted(f), 2):
            out.setdefault(e, []).append(f)
    return out


def canonical_faces(faces) -> Faces:
    """Relabel the discs (vertices >= 3) canonically, keeping the sides 0, 1, 2. Returns sorted faces."""
    ef = _edge_faces(faces)
    lab = {0: 0, 1: 1, 2: 2}
    seen = set()
    queue = deque([(0, 1), (1, 2), (0, 2)])
    while queue:
        e = queue.popleft()
        for f in ef[e]:
            if f in seen:
                continue
            seen.add(f)
            (v,) = set(f) - set(e)
            if v not in lab:
                lab[v] = len(lab)
            new = [tuple(sorted((a, v))) for a in e]
            new.sort(key=lambda d: sorted(lab[x] for x in d))
            queue.extend(new)
    assert len(seen) == len(faces), "faces are not connected"
    return tuple(sorted(tuple(sorted(lab[v] for v in f)) for f in faces))


def relabel_sides(faces, p) -> Faces:
    """Rename side s to p[s] (discs unchanged), then canonicalise."""
    return canonical_faces([tuple(p[v] if v < 3 else v for v in f) for f in faces])


# --------------------------------------------------------------------------- generation


def _children(faces, x):
    """All triangulations with one more interior vertex x (moves (3), (4), (5) above)."""
    fs = set(faces)
    ef = _edge_faces(faces)
    out = []
    # (3) a vertex in a face
    for f in faces:
        a, b, c = f
        out.append(fs - {f} | {(a, b, x), (b, c, x), (a, c, x)})
    # (4) split an interior edge a-b with opposite vertices c, d
    for (a, b), fl in ef.items():
        if len(fl) == 2:
            (c,) = set(fl[0]) - {a, b}
            (d,) = set(fl[1]) - {a, b}
            out.append(fs - set(fl) | {(a, c, x), (b, c, x), (a, d, x), (b, d, x)})
    # (5) at a vertex w: faces wab, wbc, wcd with a != d, replaced by a degree-5 vertex
    for (u, v), fl in ef.items():
        if len(fl) != 2:
            continue
        for w, b in ((u, v), (v, u)):                    # the edge w-b, its two faces wab and wbc
            for f_ab, f_bc in (fl, fl[::-1]):
                (a,) = set(f_ab) - {w, b}
                (c,) = set(f_bc) - {w, b}
                fl2 = ef[tuple(sorted((w, c)))]
                if len(fl2) != 2:
                    continue
                f_cd = fl2[0] if fl2[1] == f_bc else fl2[1]
                (d,) = set(f_cd) - {w, c}
                if d == a:
                    continue
                out.append(fs - {f_ab, f_bc, f_cd}
                           | {(w, a, x), (a, b, x), (b, c, x), (c, d, x), (d, w, x)})
    return [tuple(tuple(sorted(f)) for f in g) for g in out]


@cache
def triangulations(n: int) -> tuple[Faces, ...]:
    """All triangulations of the triangle (0, 1, 2) with interior vertices 3..n+2, up to
    relabelling the interior vertices (sides labelled), in canonical form, sorted."""
    if n == 0:
        return (((0, 1, 2),),)
    found = set()
    for faces in triangulations(n - 1):
        for child in _children(faces, n + 2):
            found.add(canonical_faces(child))
    return tuple(sorted(found))


# --------------------------------------------------------------------------- contact graphs


@dataclass(frozen=True)
class ContactGraph:
    """A triangulation read as a contact graph of n discs (sides labelled)."""

    n: int
    faces: Faces

    @cached_property
    def edges(self) -> tuple[tuple[int, int], ...]:
        """The 3n contacts (u, v), u < v (the three side-side corner edges are left out)."""
        es = {e for f in self.faces for e in itertools.combinations(f, 2)}
        return tuple(sorted(e for e in es if e[1] >= 3))

    @cached_property
    def side_contacts(self) -> tuple[tuple[int, int], ...]:
        """(side, disc index) pairs."""
        return tuple((u, v - 3) for u, v in self.edges if u < 3)

    @cached_property
    def disc_contacts(self) -> tuple[tuple[int, int], ...]:
        """(disc, disc) index pairs."""
        return tuple((u - 3, v - 3) for u, v in self.edges if u >= 3)

    def sides_of(self, i) -> tuple[int, ...]:
        """The sides touched by disc i."""
        return tuple(s for s, j in self.side_contacts if j == i)

    def role(self, i) -> str:
        """"incircle" (3 sides), "corner" (2), "side" (1) or "free" (0)."""
        return ("free", "side", "corner", "incircle")[len(self.sides_of(i))]

    @property
    def pattern(self) -> str:
        """The contacts as "0:AB 1:ABC 2:A / 01,02,12": the sides each disc touches, then the touching
        disc pairs (written without a separator, so meant for n <= 10)."""
        ds = " ".join(f"{i}:{''.join(SIDE_NAMES[s] for s in self.sides_of(i)) or '-'}" for i in range(self.n))
        pairs = ",".join(f"{i}{k}" for i, k in self.disc_contacts)
        return ds + (f" / {pairs}" if pairs else "")


# --------------------------------------------------------------------------- contact types (n <= 4)

CONTACT_TYPES: dict[str, tuple[str, str]] = {
    # label: (a representative pattern, as in the Lean docstrings; description)
    "1.01": ("0:ABC",
             "I alone"),
    "2.01": ("0:ABC 1:AB / 01",
             "I + a corner disc touching I"),
    "3.01": ("0:AB 1:ABC 2:AB / 01,02",
             "I + a chain of two corner discs in one corner, the first touching I"),
    "3.02": ("0:ABC 1:AB 2:A / 01,02,12",
             "I + a corner disc P touching I + a gap disc on a side of P's corner, touching I and P"),
    "3.03": ("0:ABC 1:AC 2:AB / 01,02",
             "I + corner discs in two corners, each touching I"),
    "3.06": ("0:BC 1:AC 2:AB / 01,02,12",
             "the Malfatti triple: a corner disc in each corner, each touching the other two"),
    "4.001": ("0:AB 1:A 2:ABC 3:A / 01,02,03,12,13",
              ("I + a corner disc P touching I + the gap disc Q between I, P and a side "
               "+ a disc on that side touching P and Q")),
    "4.002": ("0:AB 1:AB 2:A 3:ABC / 01,02,03,12",
              ("I + a chain of two corner discs P1, P2 in one corner (P1 touching I) "
               "+ a disc on a side of that corner touching P1 and P2")),
    "4.003": ("0:AB 1:AB 2:ABC 3:AB / 01,03,12",
              "I + a chain of three corner discs in one corner, the first touching I"),
    "4.004": ("0:AB 1:ABC 2:A 3:AB / 01,02,03,12",
              ("I + a chain of two corner discs P1, P2 in one corner (P1 touching I) "
               "+ a gap disc on a side of that corner touching I and P1")),
    "4.005": ("0:ABC 1:A 2:AB 3:A / 01,02,03,12,13",
              ("I + a corner disc P touching I + the gap disc Q between I, P and a side "
               "+ a disc on that side touching I and Q")),
    "4.006": ("0:ABC 1:AB 2:A 3:- / 01,02,03,12,13,23",
              ("I + a corner disc P touching I + the gap disc Q between I, P and a side "
               "+ a disc touching I, P and Q but no side")),
    "4.007": ("0:ABC 1:AB 2:B 3:A / 01,02,03,12,13",
              ("I + a corner disc P touching I + two gap discs, one on each side of P's corner, "
               "each touching I and P")),
    "4.008": ("0:ABC 1:AC 2:A 3:AB / 01,02,03,12",
              ("I + corner discs P, P' in two corners, each touching I "
               "+ a gap disc on the side through both corners, touching I and P")),
    "4.009": ("0:ABC 1:AC 2:AC 3:AB / 01,03,12",
              ("I + a chain of two corner discs in one corner and a corner disc in another, "
               "the first of each touching I")),
    "4.010": ("0:ABC 1:AC 2:C 3:AB / 01,02,03,12",
              ("I + corner discs P, P' in two corners, each touching I "
               "+ a gap disc on the side from P's corner to the empty corner, touching I and P")),
    "4.011": ("0:ABC 1:BC 2:AC 3:AB / 01,02,03",
              "I + a corner disc in each corner, each touching I"),
    "4.012": ("0:B 1:A 2:ABC 3:AB / 01,02,03,12,13",
              ("I + three mutually touching discs in one corner: a corner disc, not touching I, "
               "and a disc on each side of that corner, touching I")),
    "4.040": ("0:AB 1:BC 2:AC 3:AB / 01,02,03,12",
              "the Malfatti triple + a corner disc further into one corner, touching the Malfatti disc there"),
    "4.041": ("0:AC 1:AB 2:BC 3:A / 01,02,03,12,13",
              "the Malfatti triple + a gap disc on a side, touching the two Malfatti discs on that side"),
    "4.042": ("0:BC 1:A 2:AC 3:AB / 01,02,03,12,13",
              ("a corner disc in each corner, no I: the two on one side do not touch, a disc on that side "
               "touches all three, and the third corner disc touches the other two")),
    "4.043": ("0:BC 1:AC 2:AB 3:- / 01,02,03,12,13,23",
              "the Malfatti triple + a disc between the three, touching all of them but no side"),
}
"""The contact types for n <= 4 (see the module docstring): label -> (pattern, description)."""


def parse_pattern(pattern: str) -> tuple[int, list[tuple[int, int]]]:
    """(n, contact edges) of a pattern "0:AB 1:ABC / 01" (vertices 0..2 sides, 3 + i disc i)."""
    discs, _, pairs = pattern.partition("/")
    edges, n = [], 0
    for item in discs.split():
        i, sides = item.split(":")
        n = max(n, int(i) + 1)
        edges += [(SIDE_NAMES.index(s), 3 + int(i)) for s in sides if s != "-"]
    edges += [(3 + int(p[0]), 3 + int(p[1])) for p in pairs.replace(",", " ").split()]
    return n, edges


@dataclass(frozen=True)
class ContactClass:
    """A class of contact graphs up to relabelling the sides.

    `graph` is the representative (the labelled graph with the smallest canonical faces); `images`
    are the distinct labelled graphs of the class, each with a relabelling p (side s -> p[s]) that
    produces it from the representative. `label` is the contact type ("4.041") for n <= 4, else None;
    `index` (1, 2, ...) is the position in `contact_classes(n)`."""

    n: int
    index: int
    label: str | None
    graph: ContactGraph
    images: tuple[tuple[tuple[int, int, int], ContactGraph], ...]
    description: str

    @property
    def pattern(self) -> str:
        """The labelled pattern of the type (n <= 4), else the representative's pattern."""
        return CONTACT_TYPES[self.label][0] if self.label else self.graph.pattern

    @property
    def has_incircle(self) -> bool:
        """Whether one disc touches all three sides."""
        return any(self.graph.role(i) == "incircle" for i in range(self.n))

    @property
    def chain_allocation(self):
        """(m_alpha, m_beta, m_gamma) sorted descending, if the class is incircle + corner chains, else None.

        These are the classes of the greedy packings for n <= 4."""
        g = self.graph
        roles = [g.role(i) for i in range(self.n)]
        if roles.count("incircle") != 1 or roles.count("corner") != self.n - 1:
            return None
        return tuple(sorted(_corner_counts(g), reverse=True))

    def __repr__(self):
        return f"ContactClass({self.label or self.n}.#{self.index}: {self.description}; {len(self.images)} labelled)"


def _corner_counts(g: ContactGraph):
    """Number of discs touching exactly the two sides through each vertex alpha, beta, gamma."""
    m = [0, 0, 0]
    for i in range(g.n):
        ss = g.sides_of(i)
        if len(ss) == 2:
            m[3 - sum(ss)] += 1                          # sides {B, C} -> alpha, {C, A} -> beta, {A, B} -> gamma
    return m


def _roles(g: ContactGraph) -> str:
    """For n >= 5: the disc roles, e.g. "I + 2+1+0 corner discs + 1 side disc + 1 free disc"."""
    roles = [g.role(i) for i in range(g.n)]
    m = sorted(_corner_counts(g), reverse=True)
    parts = ["I"] if "incircle" in roles else []
    if sum(m):
        parts.append("+".join(map(str, m)) + " corner discs")
    for role, k in (("side", roles.count("side")), ("free", roles.count("free"))):
        if k:
            parts.append(f"{k} {role} disc" + "s" * (k > 1))
    return " + ".join(parts) if parts else "no discs"


def _sort_key(g: ContactGraph):
    roles = [g.role(i) for i in range(g.n)]
    m = sorted(_corner_counts(g), reverse=True)
    return (-roles.count("incircle"), -roles.count("corner"), [-x for x in m], -roles.count("side"), g.faces)


def _class_rep(faces) -> Faces:
    """The representative of a labelled triangulation's class: the smallest of its relabellings."""
    return min(relabel_sides(faces, p) for p in S3)


@cache
def contact_classes(n: int) -> tuple[ContactClass, ...]:
    """The classes of contact graphs with 3n contacts up to relabelling the sides.

    n <= 4: the contact types, sorted by label, with the descriptions of `CONTACT_TYPES` (every
    triangulation class gets exactly one label, checked here). n >= 5: no labels; sorted by the
    numbers of incircle, corner, side discs, described by these roles."""
    reps = {_class_rep(f) for f in triangulations(n)}
    labels = {}
    for label, (pattern, _) in CONTACT_TYPES.items():
        if label.startswith(f"{n}."):
            rep = _class_rep(graph_from_edges(parse_pattern(pattern)[1], n).faces)
            assert rep not in labels, f"{label} and {labels.get(rep)} are the same type"
            labels[rep] = label
    if labels:
        assert set(labels) == reps, f"n = {n}: the labelled types are not the triangulation classes"
        order = sorted(reps, key=labels.__getitem__)
    else:
        order = sorted(reps, key=lambda f: _sort_key(ContactGraph(n, f)))
    out = []
    for k, rep in enumerate(order):
        images = {}                                      # labelled image -> first p (in S3 order) giving it
        for p in S3:
            images.setdefault(relabel_sides(rep, p), p)
        label = labels.get(rep)
        g = ContactGraph(n, rep)
        out.append(ContactClass(n, k + 1, label, g, tuple((p, ContactGraph(n, f)) for f, p in images.items()),
                                CONTACT_TYPES[label][1] if label else _roles(g)))
    return tuple(out)


def contact_type(label: str) -> ContactClass:
    """The contact type with this label, e.g. contact_type("4.041")."""
    n = int(label.split(".")[0])
    for c in contact_classes(n):
        if c.label == label:
            return c
    raise KeyError(label)


def class_of(edges_or_graph, n: int | None = None) -> ContactClass:
    """The class of a labelled contact graph, given as a ContactGraph or as its 3n contact edges."""
    if isinstance(edges_or_graph, ContactGraph):
        g = edges_or_graph
    else:
        g = graph_from_edges(edges_or_graph, n)
    for c in contact_classes(g.n):
        if any(img.faces == g.faces for _, img in c.images):
            return c
    raise ValueError("not a triangulation contact graph")


def graph_from_edges(edges, n: int | None = None) -> ContactGraph:
    """The ContactGraph with the given 3n contacts (vertices 0..2 sides, 3.. discs), canonicalised.

    The faces are recovered as the triangles of the graph (sides joined pairwise) that contain no
    other vertex: for a triangulation these are the triangles whose removal leaves the rest connected."""
    edges = {tuple(sorted(e)) for e in edges}
    if n is None:
        n = max(max(e) for e in edges) - 2
    E = edges | {(0, 1), (1, 2), (0, 2)}
    if len(edges) != 3 * n:
        raise ValueError(f"expected {3 * n} contacts, got {len(edges)}")
    V = range(n + 3)
    adj = {v: set() for v in V}
    for u, v in E:
        adj[u].add(v)
        adj[v].add(u)
    faces = []
    for a, b, c in itertools.combinations(V, 3):
        if b in adj[a] and c in adj[a] and c in adj[b]:
            rest = set(V) - {a, b, c}
            if not rest or _connected(rest, adj):
                faces.append((a, b, c))
    faces = [f for f in faces if f != (0, 1, 2) or n == 0]
    if len(faces) != 2 * n + 1:
        raise ValueError("not a triangulation contact graph")
    return ContactGraph(n, canonical_faces(faces))


def _connected(vs, adj):
    vs = set(vs)
    start = next(iter(vs))
    todo, seen = [start], {start}
    while todo:
        v = todo.pop()
        for w in adj[v] & vs:
            if w not in seen:
                seen.add(w)
                todo.append(w)
    return len(seen) == len(vs)
