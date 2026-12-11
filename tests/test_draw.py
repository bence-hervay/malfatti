import math

import numpy as np
from PIL import Image

from malfatti import Triangle, contact_classes, draw, greedy, malfatti_packing, optimum, style
from malfatti.draw import Panel, ShapeRaster, display_frame, display_vertices


def test_display_orientation(shapes):
    """A bottom-left, B bottom-right, C top; side c = AB is the line y = -1 (tangent to the incircle);
    the angle at each displayed vertex is the triangle's angle there."""
    for T in shapes + [Triangle.from_degrees(120, 25), Triangle.from_degrees(20, 30)]:
        R = display_frame(T)
        assert np.allclose(R @ R.T, np.eye(2)) and np.isclose(np.linalg.det(R), 1)
        A, B, C = display_vertices(T)
        assert np.isclose(A[1], -1) and np.isclose(B[1], -1)
        assert A[0] < B[0] and C[1] > -1
        for k, (P, Q, S) in enumerate(((A, B, C), (B, C, A), (C, A, B))):
            u, v = Q - P, S - P
            ang = math.acos(u @ v / np.linalg.norm(u) / np.linalg.norm(v))
            assert math.isclose(ang, T.angles[k], abs_tol=1e-12)


def test_shape_raster():
    """Corners of the shape triangle where the angles are pi; the centre pixel is nearly equilateral;
    the antialiased coverage adds up to the triangle's area in pixels."""
    R = ShapeRaster(size=256)
    P = R.to_pixels(np.array([[0.0, 0.0], [1.0, 0.0], [0.5, math.sqrt(3) / 2]]))
    assert P[0, 0] < P[1, 0] and np.isclose(P[0, 1], P[1, 1]) and P[2, 1] < P[0, 1]
    c = R.to_pixels(np.array([0.5, math.sqrt(3) / 6]))
    assert np.allclose(R.angles[int(c[1]), int(c[0])], math.pi / 3, atol=0.02)
    assert np.allclose(R.angles.sum(-1), math.pi)
    assert math.isclose(R.cover.sum(), R.L ** 2 * math.sqrt(3) / 4, rel_tol=2e-3)


def test_figure_pixel_size(tmp_path):
    fig = draw.figure(321, 123)
    p = Panel(fig, (0, 0, 321, 123), draw.triangle_view(Triangle.equilateral()))
    p.triangle(Triangle.equilateral())
    p.discs([(0.0, 0.0)], [1.0])
    path = draw.save(fig, tmp_path / "x.png")
    im = Image.open(path)
    assert im.size == (321, 123) and im.mode == "RGB"


def test_outline_on_top_of_discs():
    """Where the incircle touches a side, the pixel at the contact point shows the white outline, not
    the disc; the contact point and line of `contacts` are drawn above the outline."""
    T = Triangle.equilateral()
    W, H = 400, 360
    fig = draw.figure(W, H)
    p = Panel(fig, (0, 0, W, H), draw.triangle_view(T))
    P = optimum(T, 1)
    p.packing_in_triangle(P)
    fig.canvas.draw()
    img = np.asarray(fig.canvas.buffer_rgba())[..., :3].astype(int)
    x, y = p.ax.transData.transform((0.0, -1.0))          # the incircle's foot on side c (display: y = -1)
    assert (img[int(H - y), int(x)] > 230).all()
    assert style.Z_DISCS < style.Z_TRIANGLE < style.Z_CONTACT_LINES < style.Z_CONTACT_POINTS


def test_graph_layout():
    """Side nodes on the outer triangle along the side normals, every disc node at the average of its
    neighbours, all strictly inside."""
    T = Triangle.from_degrees(50, 70)
    for c in contact_classes(4):
        g = c.graph
        pos = draw.graph_layout(g.n, g.edges, T, radius=2.0)
        assert np.allclose(pos[:3], 2.0 * T.normals @ display_frame(T).T)
        nb = {v: set() for v in range(g.n + 3)}
        for u, v in list(g.edges) + [(0, 1), (1, 2), (0, 2)]:
            nb[u].add(v)
            nb[v].add(u)
        for v in range(3, g.n + 3):
            assert np.allclose(pos[v], pos[list(nb[v])].mean(0))
        bary = np.linalg.solve(np.vstack([pos[:3].T, np.ones(3)]), np.vstack([pos[3:].T, np.ones(g.n)]))
        assert (bary > 0).all()


def test_disc_levels():
    """The level of a disc (its colour): the incircle 0, the j-th disc of a corner chain j, a gap disc
    one more than the deeper of its two neighbours, equal discs placed alike the same level."""
    T = Triangle.equilateral()
    assert list(draw.disc_levels(*_cr(optimum(T, 4)))) == [0, 1, 1, 1]
    assert list(draw.disc_levels(*_cr(greedy(T, 5)))) == [0, 1, 1, 1, 2]           # the fifth is a gap disc
    assert list(draw.disc_levels(*_cr(malfatti_packing(T)))) == [0, 0, 0]
    sharp = Triangle.from_angles(0.3, (math.pi - 0.3) / 2)
    assert list(draw.disc_levels(*_cr(optimum(sharp, 4)))) == [0, 1, 2, 3]         # a chain of three
    assert draw.level_colour(9) == style.DISC_LEVELS[-1]


def _cr(P):
    return P.centres, P.radii

