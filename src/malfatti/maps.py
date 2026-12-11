"""Values over shape space: the density of the optimal packing and the regions of the greedy arrangements.

Everything is vectorised over arrays of angle triples (..., 3) or of t (..., 3), so that the colour
maps of figures/ and media/ are computed pixel by pixel on a `draw.ShapeRaster`.

Greedy regions (n <= 4)
    The optimal packing of n discs is the incircle + the n - 1 largest of the values t_X^(4j)
    (`packings.chain_area`), so the shape space splits into regions by which corners those values
    come from: the labelled allocation (m_alpha, m_beta, m_gamma) and its type, the allocation
    sorted ("2+1+0"). The region boundaries are the curves t_X^j = t_Y^k (straight lines in log t).

Area fractions
    `area_fractions` counts the types at the centroids of the N^2 small triangles of the
    N-subdivision of the shape triangle (equal areas); `exact_fractions` gives the n = 3, 4 fractions
    as one-dimensional integrals (quadrature).
"""

from __future__ import annotations

import math

import numpy as np
from matplotlib.colors import to_rgb
from scipy.integrate import quad
from scipy.optimize import brentq

from . import style
from .draw import ShapeRaster
from .packings import chain_area
from .shape import angles_to_xy, t_from_angles, third_t

# --------------------------------------------------------------------------- density

def triangle_area(t):
    """Area of the triangle at inradius 1: the semiperimeter, sum cot(X/2) = sum 2 t/(1 - t^2)."""
    t = np.asarray(t, dtype=float)
    return (2 * t / (1 - t * t)).sum(-1)


def density_values(angles, n):
    """Density of the optimal packing of n <= 4 discs: pi * (its area in incircle units) / triangle area."""
    t = t_from_angles(angles)
    return math.pi * chain_area(t, n) / triangle_area(t)


# --------------------------------------------------------------------------- greedy regions

def type_name(counts) -> str:
    """'2+1+0' for chain counts (an allocation), sorted descending."""
    return "+".join(map(str, sorted((int(c) for c in counts), reverse=True)))


def corner_values(t, n):
    """log t_X^(4j) for X = alpha, beta, gamma and j = 1..n (last axis, X-major), and the matching (X, j)."""
    t = np.asarray(t, dtype=float)
    ids = [(X, j) for X in range(3) for j in range(1, n + 1)]
    logs = np.stack([4 * j * np.log(t[..., X]) for X, j in ids], axis=-1)
    return logs, ids


def greedy_map(angles, n):
    """Per shape: the labelled allocation (..., 3) of the optimal packing of n discs, and the gap in
    log scale g = log v_(n-1) - log v_(n) >= 0 between the (n-1)-th and n-th largest t_X^(4j), with the
    (X, j) of these two values. g = 0 exactly on the boundaries between allocations. Ties go to the
    corner listed first, as in `packings.best_allocation`."""
    t = t_from_angles(angles)
    logs, ids = corner_values(t, n - 1)
    order = np.argsort(-logs, axis=-1, kind="stable")
    Xs = np.array([X for X, _ in ids])
    js = np.array([j for _, j in ids])
    top = order[..., : n - 1]
    counts = np.stack([(Xs[top] == X).sum(-1) for X in range(3)], axis=-1)
    a, b = order[..., n - 2], order[..., n - 1]
    g = np.take_along_axis(logs, a[..., None], -1)[..., 0] - np.take_along_axis(logs, b[..., None], -1)[..., 0]
    return counts, g, (Xs[a], js[a]), (Xs[b], js[b])


def boundary_distance(R: ShapeRaster, n):
    """The allocation at every pixel of R and the distance in pixels to the nearest boundary between
    allocations, to first order: g / |grad g|, with the gradient exact (d log t_X/dX = -1/(2 sin 2 phi_X),
    and the angles are affine in the pixel coordinates)."""
    counts, g, (X1, j1), (X2, j2) = greedy_map(R.angles, n)
    L, s3 = R.L, math.sqrt(3)
    dang = math.pi / L * np.array([[-1.0, 1 / s3], [1.0, 1 / s3], [0.0, -2 / s3]])   # d angle / d (x, y) pixel
    phi = (math.pi - R.angles) / 4
    dlogt = -1 / (2 * np.sin(2 * phi))                                              # d log t_X / dX
    take = lambda arr, X: np.take_along_axis(arr, X[..., None], -1)[..., 0]
    grad = (4 * j1 * take(dlogt, X1))[..., None] * dang[X1] - (4 * j2 * take(dlogt, X2))[..., None] * dang[X2]
    return counts, g / np.maximum(np.linalg.norm(grad, axis=-1), 1e-300)


def region_image(R: ShapeRaster, n: int) -> np.ndarray:
    """The region map for n discs on R (uint8 RGB): one colour per arrangement type, keyed by its
    longest corner chain (style.REGION_COLOURS), with the boundaries between labelled allocations
    drawn antialiased (style.REGION_BOUNDARY_WIDTH), the outside and the outline as in R.compose."""
    counts, dist = boundary_distance(R, n)
    kind = counts.max(-1)
    rgb = np.zeros(kind.shape + (3,))
    for k, c in style.REGION_COLOURS.items():
        rgb[kind == k] = to_rgb(c)
    w = style.REGION_BOUNDARY_WIDTH * R.size / 1000
    a = np.clip(w / 2 + 0.5 - dist, 0, 1)[..., None]
    return R.compose(rgb + a * (np.array(to_rgb(style.REGION_BOUNDARY)) - rgb))


# --------------------------------------------------------------------------- areas and boundaries of the regions

def area_fractions(n, N):
    """Area fractions (of the shape triangle) of each arrangement type and of each labelled allocation,
    by the centroid rule on the N^2 small triangles of the N-subdivision."""
    types, labelled = {}, {}
    total = 0
    for i in range(N):
        pts = []
        j = np.arange(N - i)                                  # up triangles: i + j + k = N - 1
        pts.append(np.stack([np.full(len(j), i + 1 / 3), j + 1 / 3, N - 1 - i - j + 1 / 3], -1))
        j = np.arange(N - 1 - i)                              # down triangles: i + j + k = N - 2
        if len(j):
            pts.append(np.stack([np.full(len(j), i + 2 / 3), j + 2 / 3, N - 2 - i - j + 2 / 3], -1))
        ang = math.pi * np.concatenate(pts) / N
        counts, *_ = greedy_map(ang, n)
        total += len(ang)
        keys, num = np.unique(counts, axis=0, return_counts=True)
        for c, m in zip(map(tuple, keys), num):
            c = tuple(int(x) for x in c)
            labelled[c] = labelled.get(c, 0) + int(m)
            types[type_name(c)] = types.get(type_name(c), 0) + int(m)
    assert total == N * N
    return ({k: v / total for k, v in sorted(types.items())},
            {k: v / total for k, v in sorted(labelled.items(), reverse=True)})


def exact_fractions():
    """Area fractions of the arrangement types for n = 3, 4 as 1D integrals over alpha, and the largest
    error estimate of the quadratures. (t_X = tan((pi - X)/4) decreases in X; the shape triangle has
    area pi^2/2 in the (alpha, beta) plane.)

    k+0+0 (all k = n - 1 discs at A) iff t_A^k > max(t_B, t_C) iff beta and gamma both exceed
    b0 = pi - 4 arctan(t_A^k): for fixed alpha a beta-interval of length pi - alpha - 2 b0 (if > 0);
    three corners. 1+1+1 (n = 4) iff max t^2 < min t: with alpha <= beta <= gamma (one of six orders)
    iff t_A^2 < t_C iff gamma < g0 = pi - 4 arctan(t_A^2)."""
    total = math.pi ** 2 / 2

    def chain_all_in_one(k):
        f = lambda a: math.pi - a - 2 * (math.pi - 4 * math.atan(math.tan((math.pi - a) / 4) ** k))
        a1 = brentq(f, 1e-12, math.pi - 1e-12)                # f > 0 exactly for alpha < a1
        v, err = quad(f, 0, a1, epsabs=1e-14, epsrel=1e-13, limit=200)
        return 3 * v / total, 3 * err / total

    def spread():
        g0 = lambda a: math.pi - 4 * math.atan(math.tan((math.pi - a) / 4) ** 2)
        lo = lambda a: max(a, math.pi - a - g0(a))
        f = lambda a: max(0.0, (math.pi - a) / 2 - lo(a))
        pts = [brentq(lambda a: a - (math.pi - a - g0(a)), 1e-9, math.pi / 3)]
        pts.append(brentq(lambda a: (math.pi - a) / 2 - (math.pi - a - g0(a)), 1e-9, math.pi / 3))
        v, err = quad(f, 0, math.pi / 3, points=sorted(pts), epsabs=1e-14, epsrel=1e-13, limit=200)
        return 6 * v / total, 6 * err / total

    f200, e3 = chain_all_in_one(2)
    f300, e4 = chain_all_in_one(3)
    f111, e1 = spread()
    return {3: {"1+1+0": 1 - f200, "2+0+0": f200},
            4: {"1+1+1": f111, "2+1+0": 1 - f111 - f300, "3+0+0": f300}}, max(e3, e4, e1)


def boundary_straightness(L):
    """How far the n = 3, 4 region boundaries (t_X^j = t_Y^k) bend away from their chords in the shape
    triangle of side L pixels: [(boundary, max deviation / chord length, max deviation in px)]."""
    out = []

    def measure(name, ta, tb, tc):
        xy = angles_to_xy(np.stack([np.pi - 4 * np.arctan(x) for x in (ta, tb, tc)], -1))
        p, q = xy[0], xy[-1]
        e = (q - p) / np.linalg.norm(q - p)
        dev = np.abs((xy - p) @ np.array([-e[1], e[0]]))
        out.append((name, dev.max() / np.linalg.norm(q - p), dev.max() * L))

    # n = 4, 1+1+1 | 2+1+0 (two at A, one at B): t_C = t_A^2, from t_A = t_B to t_B = t_C
    tb_of = lambda ta: (1 - ta ** 3) / (ta + ta ** 2)
    a0 = brentq(lambda ta: tb_of(ta) - ta, 0.3, 0.99)
    a1 = brentq(lambda ta: tb_of(ta) - ta ** 2, 0.3, 0.999)
    ta = np.linspace(a0, a1, 4001)
    measure("n=4: 1+1+1 | 2+1+0, t_C = t_A^2", ta, tb_of(ta), ta ** 2)
    # n = 4, 2+1+0 | 3+0+0 (A): t_B = t_A^3, from t_B = t_C to the corner gamma = pi (t_A -> 1)
    a0 = brentq(lambda ta: ta ** 3 - third_t(ta, ta ** 3), 0.3, 0.999)
    ta = np.linspace(a0, 1 - 1e-9, 4001)
    measure("n=4: 2+1+0 | 3+0+0, t_B = t_A^3", ta, ta ** 3, third_t(ta, ta ** 3))
    # n = 3, 1+1+0 | 2+0+0 (A): t_B = t_A^2, from t_B = t_C to the corner gamma = pi
    a0 = brentq(lambda ta: ta ** 2 - third_t(ta, ta ** 2), 0.3, 0.999)
    ta = np.linspace(a0, 1 - 1e-9, 4001)
    measure("n=3: 1+1+0 | 2+0+0, t_B = t_A^2", ta, ta ** 2, third_t(ta, ta ** 2))
    return out
