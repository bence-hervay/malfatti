"""scripts/boundaries.py: the curves are the boundaries of the greedy arrangements, and all of them."""

import math

import numpy as np
import pytest
from scipy.spatial import cKDTree

from malfatti import Triangle
from malfatti.packings import greedy

from conftest import load_script

B = load_script("boundaries")


@pytest.mark.parametrize("n", [3, 4, 5, 6])
def test_candidates_give_the_greedy_radii(n):
    assert B.check(n, 300) < 1e-12


@pytest.mark.parametrize("n", [3, 4, 5, 6])
def test_ties_on_the_curves(n):
    """On every curve the last disc of the literal greedy packing and the largest one left out have equal radii."""
    curves = B.boundaries(n, 1500)
    assert {kind for kind, _, _ in curves} == ({"both", "logs"} if n <= 4 else set(B.KINDS))
    for _, _, p in curves:
        for angles in p[np.linspace(0, len(p) - 1, 5).astype(int)[1:-1]]:
            P = greedy(Triangle.from_angles(*angles), n)
            nxt = P.info["candidates"][0].radius
            assert nxt == pytest.approx(P.radii[-1], rel=1e-9)


@pytest.mark.parametrize("n", [3, 4, 5, 6])
def test_no_boundary_is_missing(n):
    """Where the arrangement changes between two neighbours of a grid of shapes, there is a curve nearby."""
    N = 150
    grid = np.array([(i, j, N - i - j) for i in range(1, N) for j in range(1, N - i)]) + np.array([0.31, 0.13, -0.44])
    angles = grid * math.pi / N
    angles = angles[(angles > 0).all(1)]
    t = B.tan_quarter(angles)
    cands = B.candidates(n)
    values = np.stack([f(t[:, X]) for m, f in cands.values() for X in range(3) for _ in range(m)], axis=1)
    order = np.argsort(-values, axis=1, kind="stable")[:, :n - 1]
    label = [tuple(sorted(row)) for row in order]
    index = {tuple(np.round(a * N / math.pi - [0.31, 0.13, -0.44]).astype(int)): k for k, a in enumerate(angles)}
    middle = [(angles[k] + angles[index[i + 1, j, l - 1]]) / 2 for (i, j, l), k in index.items()
              if (i + 1, j, l - 1) in index and label[k] != label[index[i + 1, j, l - 1]]]
    curves = np.concatenate([B.positions(p, 0) for _, _, p in B.boundaries(n, 3000)])
    distance, _ = cKDTree(curves).query(B.positions(np.array(middle), 0))
    assert len(middle) > N and distance.max() < 1.0 / N


def test_which_kinds_are_straight():
    for kind, _, p in B.boundaries(6, 1500):
        bend = [np.linalg.norm(B.bow(B.positions(p, logs)), axis=1).max() for logs in (0, 1)]
        assert (bend[0] < 1e-9) or kind in ("logs", "neither")
        assert (bend[1] < 1e-9) or kind in ("angles", "neither")
