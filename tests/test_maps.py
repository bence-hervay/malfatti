"""malfatti.maps: density and greedy regions over shape space."""

import math

import numpy as np

from malfatti import Triangle, best_allocation, chain_area, optimum
from malfatti.draw import ShapeRaster
from malfatti.maps import area_fractions, density_values, exact_fractions, greedy_map, region_image, triangle_area

from conftest import random_triangles


def test_triangle_area_and_density():
    """The area at inradius 1 is the semiperimeter; the density is pi * chain_area / area."""
    tris = random_triangles(50, seed=8)
    for T in tris:
        V = T.vertices
        (a, b), (c, d) = V[1] - V[0], V[2] - V[0]
        area = 0.5 * abs(a * d - b * c)
        assert math.isclose(triangle_area(np.array(T.t)), area, rel_tol=1e-12)
        assert math.isclose(triangle_area(np.array(T.t)), T.side_lengths.sum() / 2, rel_tol=1e-12)
        for n in range(1, 5):
            assert math.isclose(density_values(T.angles, n), math.pi * optimum(T, n).area / area, rel_tol=1e-12)
    E = Triangle.equilateral()
    assert math.isclose(density_values(E.angles, 1), math.pi / (3 * math.sqrt(3)), rel_tol=1e-14)


def test_greedy_map_matches_best_allocation():
    tris = random_triangles(300, seed=9)
    ang = np.array([T.angles for T in tris])
    for n in range(2, 5):
        counts, g, *_ = greedy_map(ang, n)
        assert (g >= 0).all()
        for T, c in zip(tris, counts):
            assert tuple(int(x) for x in c) == best_allocation(T.t, n)
        assert np.allclose(chain_area(np.array([T.t for T in tris]), n), [optimum(T, n).area for T in tris],
                           atol=1e-14)


def test_area_fractions_agree_with_quadrature():
    exact, err = exact_fractions()
    assert err < 1e-10
    for n in (3, 4):
        assert math.isclose(sum(exact[n].values()), 1.0, abs_tol=1e-12)
        types, labelled = area_fractions(n, 300)
        assert set(types) == set(exact[n])
        for k, v in types.items():
            assert abs(v - exact[n][k]) < 2e-3
        assert math.isclose(sum(labelled.values()), 1.0)


def test_region_image():
    R = ShapeRaster(size=128)
    img = region_image(R, 4)
    assert img.shape == (128, 128, 3) and img.dtype == np.uint8
    assert len(np.unique(img[R.cover == 1].reshape(-1, 3), axis=0)) >= 3
