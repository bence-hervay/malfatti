import math

import numpy as np
import pytest

from malfatti import Triangle, angles_from_t, angles_to_xy, quadric, t_from_angles, third_t, xy_to_angles
from malfatti.shape import S3, grid_neighbours, grid_permutation, shape_grid

from conftest import random_triangles


def test_quadric_constraint():
    """t_A t_B + t_B t_C + t_C t_A = 1 for every triangle (the phi's add up to pi/2)."""
    for T in random_triangles(200):
        assert abs(quadric(T.t)) < 1e-14
        assert abs(quadric(t_from_angles(T.angles))) < 1e-13


def test_angles_t_round_trip():
    a = np.array([0.3, 1.1, math.pi - 1.4])
    assert np.allclose(angles_from_t(t_from_angles(a)), a, atol=1e-14)
    assert abs(third_t(*t_from_angles(a)[:2]) - t_from_angles(a)[2]) < 1e-14


def test_normal_form():
    """Unit outward normals, the incircle touches every side, vertices on their two sides with the right angle."""
    for T in random_triangles(50, seed=1):
        U, V = T.normals, T.vertices
        assert np.allclose(np.linalg.norm(U, axis=1), 1, atol=1e-14)
        for i in range(3):
            y, z = (i + 1) % 3, (i + 2) % 3
            assert np.allclose(U[[y, z]] @ V[i], 1, atol=1e-11)
            e1, e2 = V[y] - V[i], V[z] - V[i]
            ang = math.acos(e1 @ e2 / np.linalg.norm(e1) / np.linalg.norm(e2))
            assert abs(ang - T.angles[i]) < 1e-9
            t = T.t[i]
            assert abs(np.linalg.norm(V[i]) - (1 + t * t) / (1 - t * t)) < 1e-9 * np.linalg.norm(V[i])
        # fixed orientation: vertices alpha, beta, gamma counterclockwise
        (x0, y0), (x1, y1), (x2, y2) = V
        assert (x1 - x0) * (y2 - y0) - (y1 - y0) * (x2 - x0) > 0


def test_shape_space_map():
    T = Triangle.equilateral()
    assert np.allclose(T.xy, [0.5, math.sqrt(3) / 6])
    a = np.array([[0.2, 1.0, math.pi - 1.2], [math.pi / 2, math.pi / 4, math.pi / 4]])
    assert np.allclose(xy_to_angles(angles_to_xy(a)), a)


def test_grid_and_relabelling():
    pts = shape_grid(12)
    assert len(pts) == 11 * 10 // 2 and (pts.sum(1) == 12).all()
    nb = grid_neighbours(pts)
    assert max(map(len, nb)) == 6
    for p in S3:
        perm = grid_permutation(pts, p)
        assert sorted(perm) == list(range(len(pts)))
    T = Triangle.from_degrees(30, 50)
    assert np.allclose(T.permuted((1, 2, 0)).t, [T.t[2], T.t[0], T.t[1]])


def test_rejects_bad_t():
    with pytest.raises(ValueError):
        Triangle((0.5, 0.5, 0.5))
