"""Discs, packings and their contacts.

A packing is a list of discs in a `Triangle` (normal form: unit incircle at the origin).
Areas are reported in units of the incircle area pi r_in^2, so the area of a packing is sum r_i^2.

Contact-graph vertex convention (shared with `graphs` and `realise`):
vertices 0, 1, 2 are the sides A, B, C and vertex 3 + i is disc i.
"""

from __future__ import annotations

import math
from dataclasses import dataclass, field

import numpy as np

from .shape import SIDE_NAMES, Triangle


@dataclass(frozen=True)
class Disc:
    """A closed disc. `kind` says how it was built ("incircle", "corner", "gap", "triple",
    "malfatti", or the contact role "side"/"free" in realisations); `label` is for display."""

    centre: tuple[float, float]
    radius: float
    kind: str = ""
    label: str = ""

    @property
    def c(self) -> np.ndarray:
        """The centre as an array."""
        return np.array(self.centre, dtype=float)


@dataclass(frozen=True)
class Contact:
    """A tangency between vertices u < v of the contact graph (0, 1, 2 = sides; 3 + i = disc i)."""

    u: int
    v: int
    point: tuple[float, float]

    @property
    def names(self) -> tuple[str, str]:
        """Readable names of the two touching objects, e.g. ("A", "disc 2")."""
        f = lambda w: SIDE_NAMES[w] if w < 3 else f"disc {w - 3}"
        return f(self.u), f(self.v)


@dataclass(frozen=True)
class Packing:
    """Discs in a triangle. `area` is sum r^2 (units of the incircle area)."""

    triangle: Triangle
    discs: tuple[Disc, ...]
    info: dict = field(default_factory=dict, compare=False)

    @property
    def n(self) -> int:
        """Number of discs."""
        return len(self.discs)

    @property
    def centres(self) -> np.ndarray:
        """(n, 2) array of centres."""
        return np.array([d.centre for d in self.discs], dtype=float).reshape(-1, 2)

    @property
    def radii(self) -> np.ndarray:
        """(n,) array of radii (relative to the inradius)."""
        return np.array([d.radius for d in self.discs], dtype=float)

    @property
    def area(self) -> float:
        """Total area in units of the incircle area: sum r_i^2."""
        return float(sum(d.radius ** 2 for d in self.discs))

    def slacks(self):
        """Side slacks (n, 3): 1 - <u_s, c_i> - r_i, and pair gaps {(i, k): |c_i - c_k| - r_i - r_k}."""
        C, r = self.centres, self.radii
        side = 1 - C @ self.triangle.normals.T - r[:, None]
        pair = {(i, k): float(math.dist(C[i], C[k]) - r[i] - r[k])
                for i in range(self.n) for k in range(i + 1, self.n)}
        return side, pair

    def is_valid(self, tol=1e-9) -> bool:
        """Positive radii, every disc inside the triangle and no two overlapping (relative tolerance)."""
        if self.n == 0:
            return True
        r = self.radii
        if r.min() <= 0:
            return False
        side, pair = self.slacks()
        if (side < -tol * r[:, None]).any():
            return False
        return all(g >= -tol * (r[i] + r[k]) for (i, k), g in pair.items())

    def contacts(self, tol=1e-9) -> list[Contact]:
        """All tangencies with |slack| <= tol (relative to the radii involved), with contact points."""
        C, r, U = self.centres, self.radii, self.triangle.normals
        side, pair = self.slacks()
        out = []
        for i in range(self.n):
            for s in range(3):
                if abs(side[i, s]) <= tol * r[i]:
                    out.append(Contact(s, 3 + i, tuple(C[i] + r[i] * U[s])))
        for (i, k), g in pair.items():
            if abs(g) <= tol * (r[i] + r[k]):
                d = C[k] - C[i]
                out.append(Contact(3 + i, 3 + k, tuple(C[i] + r[i] * d / np.linalg.norm(d))))
        return out

    def contact_edges(self, tol=1e-9) -> tuple[tuple[int, int], ...]:
        """The contact graph as sorted edges (u, v), u < v, in the vertex convention above."""
        return tuple(sorted((c.u, c.v) for c in self.contacts(tol)))

    def __repr__(self):
        rs = ", ".join(f"{d.kind or '?'} {d.radius:.6g}" for d in self.discs)
        return f"Packing(n={self.n}, area={self.area:.12g}, discs=[{rs}])"
