"""Special packings: corner chains, the optimum for n <= 4, the literal greedy, Malfatti circles.

All radii are relative to the inradius (unit incircle), areas are in units of the incircle area.

Corner chains
    The j-th disc of the chain in corner X touches both sides through X and the previous disc
    (j = 0 is the incircle). Consecutive radii have ratio (1 - sin(X/2))/(1 + sin(X/2)) = t_X^2,
    so the j-th disc has radius t_X^(2j) and area t_X^(4j). It is the image of the incircle under
    the homothety at V_X with ratio t_X^(2j), so its centre is (1 - t_X^(2j)) V_X.

Optimum for n <= 4 (Melissen's conjecture, proved in Lean for n <= 4)
    Incircle + the n - 1 largest of {t_X^(4j) : X = alpha, beta, gamma, j >= 1}:
    area 1 + (sum of the n - 1 largest t_X^(4j)) = Lean's `greedyArea T n`.

The literal greedy
    The incircle first, then always the largest disc that still fits. The free space is a union of
    regions bounded by three mutually tangent boundary pieces, and the largest disc in such a region
    is the one tangent to all three:
      corner (2 sides through X + disc of radius rho):  radius rho t_X^2 (the next chain disc);
      gap    (a side + two tangent discs k1, k2):        sqrt k = sqrt k1 + sqrt k2  (Descartes with a line);
      triple (three mutually tangent discs):             k = k1 + k2 + k3 + 2 sqrt(k1 k2 + k2 k3 + k3 k1),
    where k = 1/r is the curvature. The first gap disc in corner X (side, incircle, first chain disc)
    has sqrt k = 1 + 1/t_X, i.e. radius t_X^2/(1 + t_X)^2.

Malfatti circles
    Three mutually tangent discs, each touching two sides. At inradius 1 the disc in corner X has
    radius r_X = (1 + t_X)/((1 + t_Y)(1 + t_Z)) (rational in t), centre (1 - r_X) V_X.
"""

from __future__ import annotations

import heapq
import itertools
import math

import numpy as np

from .discs import Disc, Packing
from .shape import ANGLE_NAMES, SIDE_NAMES, Triangle

CORNER_SIDES = ((1, 2), (2, 0), (0, 1))
"""The two sides through each vertex: alpha = B cap C, beta = C cap A, gamma = A cap B."""


# --------------------------------------------------------------------------- closed forms

def corner_radius(t, j):
    """Radius t^(2j) of the j-th chain disc in a corner with parameter t (j = 0: incircle)."""
    return t ** (2 * j)


def gap_radius(t):
    """Radius t^2/(1 + t)^2 of the disc touching a side, the incircle and the first chain disc."""
    return t * t / (1 + t) ** 2


def malfatti_radii(t):
    """Malfatti radii r_X = (1 + t_X)/((1 + t_Y)(1 + t_Z)) at inradius 1, as an array (r_alpha, r_beta, r_gamma)."""
    a, b, c = (float(x) for x in t)
    return np.array([(1 + a) / ((1 + b) * (1 + c)), (1 + b) / ((1 + c) * (1 + a)), (1 + c) / ((1 + a) * (1 + b))])


# --------------------------------------------------------------------------- corner chains

def corner_disc(T: Triangle, X: int, j: int) -> Disc:
    """The j-th chain disc (j >= 1) in corner X: radius t_X^(2j), centre (1 - r) V_X."""
    r = corner_radius(T.t[X], j)
    c = (1 - r) * T.vertices[X]
    return Disc((float(c[0]), float(c[1])), r, "corner", f"corner {ANGLE_NAMES[X]} {j}")


def incircle() -> Disc:
    """The unit incircle at the origin."""
    return Disc((0.0, 0.0), 1.0, "incircle", "incircle")


def chain_packing(T: Triangle, allocation) -> Packing:
    """Incircle + allocation[X] chain discs in corner X. Area 1 + sum_X sum_{j <= m_X} t_X^(4j)."""
    discs = [incircle()]
    for X in range(3):
        discs += [corner_disc(T, X, j) for j in range(1, allocation[X] + 1)]
    return Packing(T, tuple(discs), {"allocation": tuple(allocation)})


def best_allocation(t, n) -> tuple[int, int, int]:
    """How many of the n - 1 largest values t_X^(4j) lie in each corner, as (m_alpha, m_beta, m_gamma).

    Where values are equal, the one at the corner listed first (alpha, then beta, then gamma) counts
    as larger; e.g. (1, 1, 0) for n = 3 in the equilateral triangle."""
    if n < 1:
        raise ValueError("n >= 1")
    cands = sorted((-t[X] ** (4 * j), X, j) for X in range(3) for j in range(1, n))
    m = [0, 0, 0]
    for _, X, _ in cands[: n - 1]:
        m[X] += 1
    return tuple(m)


def chain_area(t, n):
    """1 + (sum of the n - 1 largest t_X^(4j)): the best chain allocation, Lean's `greedyArea T n`.

    `t` is one shape (3,) or an array of shapes (..., 3); returns a float or an array (...)."""
    if n < 1:
        raise ValueError("n >= 1")
    t = np.asarray(t, dtype=float)
    j = np.arange(1, n)
    vals = (t[..., :, None] ** (4 * j)).reshape(t.shape[:-1] + (-1,))      # (..., 3 (n - 1))
    top = -np.sort(-vals, axis=-1)[..., : n - 1]                             # largest first
    out = 1.0 + top.sum(-1)
    return float(out) if out.ndim == 0 else out


def best_chain_packing(T: Triangle, n) -> Packing:
    """Incircle + the best allocation of n - 1 corner-chain discs (any n; optimal for n <= 4)."""
    return chain_packing(T, best_allocation(T.t, n))


def optimum(T: Triangle, n) -> Packing:
    """The optimal packing of n <= 4 discs: incircle + best chain allocation (Lean: `melissen` for n <= 4)."""
    if not 1 <= n <= 4:
        raise ValueError("the optimum is known (and proved in Lean) only for 1 <= n <= 4; "
                         "see best_chain_packing and greedy for larger n")
    return best_chain_packing(T, n)


# --------------------------------------------------------------------------- Malfatti circles

def malfatti_packing(T: Triangle) -> Packing:
    """The Malfatti circles: disc X touches the two sides through X and the other two discs."""
    r = malfatti_radii(T.t)
    discs = []
    for X in range(3):
        c = (1 - r[X]) * T.vertices[X]
        discs.append(Disc((float(c[0]), float(c[1])), float(r[X]), "malfatti", f"Malfatti {ANGLE_NAMES[X]}"))
    return Packing(T, tuple(discs))


# --------------------------------------------------------------------------- the literal greedy

def gap_disc(T: Triangle, s: int, p: Disc, q: Disc) -> Disc:
    """The disc touching side s and the tangent discs p, q (both touching s), between them.

    sqrt k = sqrt k1 + sqrt k2 (k = 1/r): two tangent discs on a line have feet 2 sqrt(r1 r2) apart.
    E.g. gap_disc(T, s, incircle(), corner_disc(T, X, 1)) for a side s through X has radius
    t_X^2/(1 + t_X)^2 (`gap_radius`)."""
    r = 1 / (1 / math.sqrt(p.radius) + 1 / math.sqrt(q.radius)) ** 2
    u = T.normals[s]
    fp, fq = p.c + p.radius * u, q.c + q.radius * u          # feet on the side, 2 sqrt(r_p r_q) apart
    e = (fq - fp) / np.linalg.norm(fq - fp)
    c = fp + 2 * math.sqrt(p.radius * r) * e - r * u
    return Disc((float(c[0]), float(c[1])), r, "gap", f"gap on side {SIDE_NAMES[s]}")


def _triple_disc(p: Disc, q: Disc, w: Disc) -> Disc:
    """Disc in the interstice of three mutually tangent discs (inner Soddy circle)."""
    k1, k2, k3 = 1 / p.radius, 1 / q.radius, 1 / w.radius
    r = 1 / (k1 + k2 + k3 + 2 * math.sqrt(k1 * k2 + k2 * k3 + k3 * k1))
    # |c - c_i|^2 = (r + r_i)^2 for i = p, q, w: subtracting the first equation leaves a 2x2 linear system
    P = [p.c, q.c, w.c]
    R = [p.radius + r, q.radius + r, w.radius + r]
    A = np.array([2 * (P[1] - P[0]), 2 * (P[2] - P[0])])
    b = np.array([R[0] ** 2 - R[1] ** 2 + P[1] @ P[1] - P[0] @ P[0],
                  R[0] ** 2 - R[2] ** 2 + P[2] @ P[2] - P[0] @ P[0]])
    c = np.linalg.solve(A, b)
    return Disc((float(c[0]), float(c[1])), r, "triple", "triple")


def greedy(T: Triangle, n: int) -> Packing:
    """The literal greedy packing of n discs (incircle first, then each time the largest disc that fits).

    Ties are broken by creation order of the candidate (first corner alpha, then beta, then gamma).
    `info["regions"][i]` says where disc i was put, with the indices of the discs bounding the region:
    ("start",) for the incircle, ("corner", X, parent, j) for the j-th chain disc in corner X,
    ("gap", side, p, q), ("triple", p, q, w). `info["candidates"]` lists the discs that would come
    next, largest first (one per free region)."""
    discs: list[Disc] = []
    regions: list[tuple] = []
    heap, count = [], itertools.count()

    def offer(disc, region):
        heapq.heappush(heap, (-disc.radius, next(count), disc, region))

    def place(disc, region):
        i = len(discs)
        discs.append(disc)
        regions.append(region)
        if region[0] == "start":
            for X in range(3):
                offer(corner_disc(T, X, 1), ("corner", X, i, 1))
        elif region[0] == "corner":                     # children: next chain disc, two gaps
            _, X, parent, j = region
            offer(corner_disc(T, X, j + 1), ("corner", X, i, j + 1))
            for s in CORNER_SIDES[X]:
                offer(gap_disc(T, s, discs[parent], disc), ("gap", s, parent, i))
        elif region[0] == "gap":                        # children: two gaps, one triple
            _, s, p, q = region
            offer(gap_disc(T, s, discs[p], disc), ("gap", s, p, i))
            offer(gap_disc(T, s, disc, discs[q]), ("gap", s, i, q))
            offer(_triple_disc(discs[p], discs[q], disc), ("triple", p, q, i))
        else:                                           # triple: three triples
            _, p, q, w = region
            for a, b in ((p, q), (q, w), (p, w)):
                offer(_triple_disc(discs[a], discs[b], disc), ("triple", a, b, i))

    if n >= 1:
        place(incircle(), ("start",))
    while len(discs) < n:
        _, _, disc, region = heapq.heappop(heap)
        place(disc, region)
    cands = [d for _, _, d, _ in sorted(heap)]
    return Packing(T, tuple(discs), {"candidates": cands, "regions": regions})
