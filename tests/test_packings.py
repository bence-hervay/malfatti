import math

import numpy as np
import pytest

from malfatti import (
    Triangle,
    best_allocation,
    chain_area,
    contact_type,
    corner_disc,
    gap_disc,
    gap_radius,
    greedy,
    incircle,
    malfatti_packing,
    malfatti_radii,
    optimum,
    realisations,
)
from malfatti.packings import CORNER_SIDES

from conftest import random_triangles


def test_chain_ratio_is_t_squared(shapes):
    """Consecutive chain discs: ratio (1 - sin(X/2))/(1 + sin(X/2)) = t_X^2, each touching both sides and the previous disc."""
    for T in shapes:
        for X in range(3):
            s = math.sin(T.angles[X] / 2)
            assert abs((1 - s) / (1 + s) - T.t[X] ** 2) < 1e-14
            prev = (np.zeros(2), 1.0)
            for j in range(1, 5):
                d = corner_disc(T, X, j)
                assert abs(d.radius / prev[1] - T.t[X] ** 2) < 1e-13
                sl = T.slack(d.c, d.radius)
                assert np.allclose(np.delete(sl, X), 0, atol=1e-12) and sl[X] > 0
                assert abs(np.linalg.norm(d.c - prev[0]) - d.radius - prev[1]) < 1e-12
                prev = (d.c, d.radius)


def test_gap_disc(shapes):
    """The disc touching a side, the incircle and the first chain disc has radius t^2/(1 + t)^2: from
    gap_disc directly (touching all three, between them) and as the greedy places it."""
    for T in shapes:
        for X in range(3):
            P1 = corner_disc(T, X, 1)
            for s in CORNER_SIDES[X]:
                d = gap_disc(T, s, incircle(), P1)
                assert abs(d.radius - gap_radius(T.t[X])) < 1e-14
                assert abs(T.slack(d.c, d.radius)[s]) < 1e-12 and (T.slack(d.c, d.radius) > -1e-12).all()
                for q in (incircle(), P1):
                    assert abs(np.linalg.norm(d.c - q.c) - d.radius - q.radius) < 1e-12
                assert gap_disc(T, s, P1, incircle()).centre == pytest.approx(d.centre, abs=1e-12)
        P = greedy(T, 40)
        regs = P.info["regions"]
        first = {i: r[1] for i, r in enumerate(regs) if r[0] == "corner" and r[3] == 1}   # disc -> corner
        gaps = [(d, first[r[3]]) for d, r in zip(P.discs, regs) if r[0] == "gap" and r[2] == 0 and r[3] in first]
        assert gaps
        for d, X in gaps:
            assert abs(d.radius - gap_radius(T.t[X])) < 1e-13


def test_malfatti_radii_closed_form():
    """r_X = (1 + t_X)/((1 + t_Y)(1 + t_Z)) against a numerical solve of the Malfatti contact graph."""
    malfatti = contact_type("3.06")
    for T in random_triangles(8, seed=2, min_angle=0.05):
        P = malfatti_packing(T)
        assert P.is_valid()
        C, r = P.centres, P.radii
        for i, k in [(0, 1), (1, 2), (0, 2)]:
            assert abs(np.linalg.norm(C[i] - C[k]) - r[i] - r[k]) < 1e-12
        sols = realisations(malfatti.graph, T, starts=32)
        assert len(sols) == 1
        assert np.allclose(sorted(sols[0].packing.radii), sorted(malfatti_radii(T.t)), atol=1e-11)


def test_chain_area_vectorised():
    """chain_area on an array of shapes equals the definition 1 + (sum of the n - 1 largest t_X^(4j)),
    shape by shape, and returns a float for one shape."""
    tris = random_triangles(500, seed=6)
    t = np.array([T.t for T in tris])
    for n in range(1, 7):
        vec = chain_area(t, n)
        assert vec.shape == (500,)
        for T, v in zip(tris, vec):
            vals = sorted((T.t[X] ** (4 * j) for X in range(3) for j in range(1, n)), reverse=True)
            assert abs(v - (1 + sum(vals[: n - 1]))) < 1e-14
        assert isinstance(chain_area(tris[0].t, n), float) and chain_area(tris[0].t, n) == vec[0]
    assert chain_area(t.reshape(25, 20, 3), 4).shape == (25, 20)


def test_best_allocation_ties():
    """Equal values go to the corner listed first."""
    E = Triangle.equilateral()
    assert best_allocation(E.t, 3) == (1, 1, 0) and best_allocation(E.t, 4) == (1, 1, 1)
    assert best_allocation(Triangle.isosceles(math.radians(100)).t, 3) == (0, 1, 1)


def test_greedy_equals_chain_allocation_for_n_le_4():
    for T in random_triangles(2000, seed=3):
        G = greedy(T, 4)
        for n in range(1, 5):
            assert abs(float((G.radii[:n] ** 2).sum()) - chain_area(T.t, n)) < 1e-13
        assert all(d.kind in ("incircle", "corner") for d in G.discs)


def test_optimum_is_greedy_and_valid(shapes):
    for T in shapes:
        for n in range(1, 5):
            P = optimum(T, n)
            assert P.is_valid() and abs(P.area - chain_area(T.t, n)) < 1e-14
            assert abs(P.area - greedy(T, n).area) < 1e-13
            assert sum(P.info["allocation"]) == n - 1 == sum(best_allocation(T.t, n))
    with pytest.raises(ValueError):
        optimum(Triangle.equilateral(), 5)


def test_greedy_valid_and_gap_disc_at_n5():
    for T in random_triangles(30, seed=4, min_angle=0.02):
        P = greedy(T, 10)
        assert P.is_valid(1e-9)
        assert all(r1 >= r2 - 1e-15 for r1, r2 in zip(P.radii, P.radii[1:]))
    E = greedy(Triangle.equilateral(), 5)
    assert [d.kind for d in E.discs] == ["incircle", "corner", "corner", "corner", "gap"]
    assert E.area > chain_area(Triangle.equilateral().t, 5) + 0.004
