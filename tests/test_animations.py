"""scripts/animations.py: the paths, the placement of the triangle and one rendered frame (no ffmpeg)."""

import math
from dataclasses import replace

import numpy as np
import pytest

from malfatti import style
from malfatti.draw import display_vertices
from malfatti.maps import type_name
from malfatti.packings import best_allocation

from conftest import load_script

A = load_script("animations")


def frames(spec, fps=style.VIDEO_FPS):
    N = round(spec.seconds * fps)
    return np.arange(N) / N


@pytest.mark.parametrize("name", list(A.SPECS))
def test_path_closed_uniform_inside(name):
    """The path is closed, its frames are evenly spaced along it (constant speed), and it stays
    strictly inside shape space."""
    path = A.SPECS[name].path
    assert np.allclose(path.xy(0.0), path.xy(1.0), atol=1e-12)
    s = frames(A.SPECS[name])
    P = path.xy(np.append(s, 1.0))
    steps = np.linalg.norm(np.diff(P, axis=0), axis=-1)
    assert steps.max() / steps.min() < 1.01
    assert (path.angles(s) > math.radians(15)).all()


def test_parametrisation_keeps_angles_moderate():
    A_ = np.degrees(A.SPECS["parametrisation"].path.angles(np.linspace(0, 1, 5001)))
    assert A_.min() > 30 and A_.max() > 90          # never sharp, but obtuse triangles occur


def test_packing_visits_every_type_without_flicker():
    """All three n = 4 arrangement types occur, every one in all three labellings, and each stretch
    with one optimal arrangement lasts at least a second."""
    spec = A.SPECS["packing"]
    allocs = [best_allocation(A.triangle_at(p).t, 4) for p in spec.path.xy(frames(spec))]
    assert {type_name(a) for a in allocs} == {"1+1+1", "2+1+0", "3+0+0"}
    assert {a for a in allocs if max(a) == 3} == {(3, 0, 0), (0, 3, 0), (0, 0, 3)}
    switches = [k for k in range(len(allocs)) if allocs[k] != allocs[k - 1]]
    gaps = np.diff(switches + [switches[0] + len(allocs)])
    assert gaps.min() >= style.VIDEO_FPS


@pytest.mark.parametrize("anchor", ["box", "incircle"])
@pytest.mark.parametrize("name", list(A.SPECS))
def test_every_frame_fits(name, anchor):
    """With the common scale and the per-frame centre, every vertex stays inside the panel."""
    spec = replace(A.SPECS[name], anchor=anchor)
    W, H = style.VIDEO_SIZE
    w = W - H
    scale, centre = A.placement(spec, w, H)
    s = frames(spec)
    V = np.array([display_vertices(A.triangle_at(p)) for p in spec.path.xy(s)])
    px = (V - centre(s)[:, None, :]) * scale                   # relative to the panel centre
    assert (np.abs(px[..., 0]) <= w / 2).all() and (np.abs(px[..., 1]) <= H / 2).all()


def test_frame_renders():
    scene = A.Scene(A.SPECS["packing"], 320, 160)
    img = scene.frame(0.3)
    assert img.shape == (160, 320, 3) and img.dtype == np.uint8
    right = img[:, 160:].astype(int)
    levels = np.array([[int(c[i:i + 2], 16) for i in (1, 3, 5)] for c in style.DISC_LEVELS])
    near = np.abs(right[..., None, :] - levels).max(-1).min(-1) < 30
    assert near.sum() > 100                                     # the discs, in their level colours
