"""Triangle shapes and the parametrisation t_X = tan((pi - X)/4).

Normal form
-----------
Every triangle is scaled and moved so that its incircle is the unit circle at the origin.
Side s is then the line <u_s, x> = 1, where u_s is the outward unit normal, and a disc
(c, r) lies inside the triangle iff 1 - <u_s, c> - r >= 0 for s = A, B, C.

Index i in {0, 1, 2} names both the angle (alpha, beta, gamma) and the opposite side (A, B, C).
The orientation is fixed: the outward normals point at the angles

    u_A: 0,    u_B: 4 phi_C = pi - gamma,    u_C: 4 phi_C + 4 phi_A = 2 pi - 4 phi_B,

so going counterclockwise one meets side A, vertex gamma, side B, vertex alpha, side C, vertex beta.

The parametrisation
-------------------
    phi_X = (pi - X)/4 in (0, pi/4),    t_X = tan(phi_X) in (0, 1).

The phi's add up to pi/2, so the shapes form the quadric patch

    t_A t_B + t_B t_C + t_C t_A = 1,    0 < t < 1,

with t_C = (1 - t_A t_B)/(t_A + t_B). Small t means a wide angle, t -> 1 a sharp one.
cos 4 phi and sin 4 phi are rational in t:

    cos 4phi = ((1 - t^2)^2 - 4 t^2)/(1 + t^2)^2,    sin 4phi = 4 t (1 - t^2)/(1 + t^2)^2,

and sin(X/2) = cos 2phi = (1 - t^2)/(1 + t^2), so vertex X is at distance (1 + t^2)/(1 - t^2).

Shape space
-----------
The angle triples (alpha, beta, gamma), alpha + beta + gamma = pi, are drawn as points of an
equilateral triangle by the barycentric map

    (alpha, beta, gamma) -> (alpha P_A + beta P_B + gamma P_C)/pi,
    P_A = (0, 0), P_B = (1, 0), P_C = (1/2, sqrt(3)/2),

so the corner P_A is the degenerate shape alpha = pi, and the centre is the equilateral triangle.
"""

from __future__ import annotations

import itertools
import math
from dataclasses import dataclass
from functools import cached_property

import numpy as np

ANGLE_NAMES = ("alpha", "beta", "gamma")
SIDE_NAMES = ("A", "B", "C")
S3 = tuple(itertools.permutations(range(3)))
"""The six relabellings of (A, B, C), as tuples p meaning: index s becomes p[s]."""

SHAPE_CORNERS = np.array([[0.0, 0.0], [1.0, 0.0], [0.5, math.sqrt(3) / 2]])
"""Corners P_A, P_B, P_C of the shape-space triangle (where alpha, beta, gamma -> pi)."""


# --------------------------------------------------------------------------- angles <-> phi <-> t

def phi_from_angles(angles):
    """phi_X = (pi - X)/4, elementwise."""
    return (math.pi - np.asarray(angles, dtype=float)) / 4


def t_from_angles(angles):
    """t_X = tan((pi - X)/4), elementwise."""
    return np.tan(phi_from_angles(angles))


def angles_from_t(t):
    """X = pi - 4 arctan(t_X), elementwise."""
    return math.pi - 4 * np.arctan(np.asarray(t, dtype=float))


def third_t(ta, tb):
    """The t_C completing (t_A, t_B) on the quadric: t_C = (1 - t_A t_B)/(t_A + t_B)."""
    return (1 - ta * tb) / (ta + tb)


def quadric(t):
    """t_A t_B + t_B t_C + t_C t_A - 1; zero exactly for the t of a triangle."""
    ta, tb, tc = (np.asarray(x, dtype=float) for x in t)
    return ta * tb + tb * tc + tc * ta - 1


def cos4phi(t):
    """cos 4 phi = ((1 - t^2)^2 - 4 t^2)/(1 + t^2)^2 = -cos X."""
    t2 = t * t
    return ((1 - t2) ** 2 - 4 * t2) / (1 + t2) ** 2


def sin4phi(t):
    """sin 4 phi = 4 t (1 - t^2)/(1 + t^2)^2 = sin X."""
    t2 = t * t
    return 4 * t * (1 - t2) / (1 + t2) ** 2


# --------------------------------------------------------------------------- shape space

def angles_to_xy(angles):
    """Barycentric map of angle triples (..., 3) to points (..., 2) of the shape-space triangle."""
    a = np.asarray(angles, dtype=float)
    return (a / math.pi) @ SHAPE_CORNERS


def xy_to_angles(xy):
    """Inverse of `angles_to_xy`: points (..., 2) to angle triples (..., 3) (no range check)."""
    p = np.asarray(xy, dtype=float)
    x, y = p[..., 0], p[..., 1]
    gamma = y / (math.sqrt(3) / 2)
    beta = x - gamma / 2
    alpha = 1 - beta - gamma
    return math.pi * np.stack([alpha, beta, gamma], axis=-1)


def shape_grid(N):
    """Integer triples (i, j, k), i + j + k = N, all >= 1: the shapes with angles pi (i, j, k)/N.

    Returns an (M, 3) int array, M = (N - 1)(N - 2)/2. The grid is invariant under S3."""
    return np.array([(i, j, N - i - j) for i in range(1, N) for j in range(1, N - i)], dtype=int)


def grid_neighbours(points):
    """For each grid triple, the indices of its (up to 6) neighbours (i +- 1, j -+ 1, ...)."""
    index = {tuple(p): k for k, p in enumerate(map(tuple, points))}
    steps = [(1, -1, 0), (-1, 1, 0), (1, 0, -1), (-1, 0, 1), (0, 1, -1), (0, -1, 1)]
    return [[index[q] for d in steps if (q := (p[0] + d[0], p[1] + d[1], p[2] + d[2])) in index]
            for p in map(tuple, points)]


def grid_permutation(points, p):
    """Index map for relabelling sides by p: entry q is the index of the triple P with P[s] = Q[p[s]]."""
    index = {tuple(x): k for k, x in enumerate(map(tuple, points))}
    return np.array([index[(Q[p[0]], Q[p[1]], Q[p[2]])] for Q in map(tuple, points)])


# --------------------------------------------------------------------------- the triangle

@dataclass(frozen=True)
class Triangle:
    """A triangle in normal form (unit incircle at the origin, fixed orientation), given by t.

    Build it with `Triangle.from_angles`, `Triangle.from_t`, `Triangle.equilateral` or
    `Triangle.isosceles`; `t` must lie on the quadric (checked to 1e-9)."""

    t: tuple[float, float, float]

    def __post_init__(self):
        t = tuple(float(x) for x in self.t)
        object.__setattr__(self, "t", t)
        if not all(0 < x < 1 for x in t):
            raise ValueError(f"need 0 < t < 1, got {t}")
        if abs(quadric(t)) > 1e-9:
            raise ValueError(f"t is not on the quadric t_A t_B + t_B t_C + t_C t_A = 1: {t}")

    # constructors
    @classmethod
    def from_t(cls, ta, tb, tc=None):
        """From t_A, t_B (and t_C, which defaults to the value on the quadric)."""
        return cls((ta, tb, third_t(ta, tb) if tc is None else tc))

    @classmethod
    def from_angles(cls, alpha, beta, gamma=None):
        """From the angles in radians (gamma defaults to pi - alpha - beta)."""
        if gamma is None:
            gamma = math.pi - alpha - beta
        if abs(alpha + beta + gamma - math.pi) > 1e-9:
            raise ValueError("angles must add up to pi")
        ta, tb = math.tan((math.pi - alpha) / 4), math.tan((math.pi - beta) / 4)
        return cls((ta, tb, third_t(ta, tb)))

    @classmethod
    def from_degrees(cls, alpha, beta, gamma=None):
        """From the angles in degrees (gamma defaults to 180 - alpha - beta)."""
        g = None if gamma is None else math.radians(gamma)
        return cls.from_angles(math.radians(alpha), math.radians(beta), g)

    @classmethod
    def equilateral(cls):
        """t = 1/sqrt(3) at every corner."""
        s = 1 / math.sqrt(3)
        return cls((s, s, s))

    @classmethod
    def isosceles(cls, apex):
        """Apex angle `apex` (radians) at alpha, equal base angles beta = gamma."""
        b = (math.pi - apex) / 2
        return cls.from_angles(apex, b, b)

    # derived data
    @cached_property
    def angles(self) -> np.ndarray:
        """(alpha, beta, gamma) in radians."""
        return angles_from_t(self.t)

    @cached_property
    def normals(self) -> np.ndarray:
        """(3, 2) array of outward unit normals u_A, u_B, u_C (rational in t)."""
        _, tb, tc = self.t
        return np.array([[1.0, 0.0], [cos4phi(tc), sin4phi(tc)], [cos4phi(tb), -sin4phi(tb)]])

    @cached_property
    def vertices(self) -> np.ndarray:
        """(3, 2) array of vertices: V_alpha = B cap C, V_beta = C cap A, V_gamma = A cap B.

        V_X = (u_Y + u_Z)/(1 + <u_Y, u_Z>) for the two sides Y, Z through X."""
        U = self.normals
        out = []
        for i in range(3):
            y, z = (i + 1) % 3, (i + 2) % 3
            out.append((U[y] + U[z]) / (1 + U[y] @ U[z]))
        return np.array(out)

    @cached_property
    def side_lengths(self) -> np.ndarray:
        """Lengths of sides A, B, C (side s = 2 (cot(Y/2) + cot(Z/2)) at inradius 1; cot(X/2) = 2t/(1 - t^2))."""
        V = self.vertices
        return np.array([np.linalg.norm(V[(i + 1) % 3] - V[(i + 2) % 3]) for i in range(3)])

    @property
    def xy(self) -> np.ndarray:
        """This shape's point in the shape-space triangle."""
        return angles_to_xy(self.angles)

    def permuted(self, p):
        """The triangle whose side p[s] has the angle opposite side s here (a relabelling)."""
        t = [0.0] * 3
        for s in range(3):
            t[p[s]] = self.t[s]
        return Triangle(tuple(t))

    def slack(self, centre, radius):
        """1 - <u_s, c> - r for the three sides: all >= 0 iff the disc is inside."""
        return 1 - self.normals @ np.asarray(centre, dtype=float) - radius

    def __repr__(self):
        deg = ", ".join(f"{math.degrees(a):.6g}" for a in self.angles)
        return f"Triangle(angles=({deg}) deg, t=({', '.join(f'{x:.6g}' for x in self.t)}))"
