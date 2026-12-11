"""scripts/figures.py: properties of the rendered figures that are easy to break by changing a style constant."""

import numpy as np
from PIL import Image
from scipy import ndimage

from conftest import load_script

F = load_script("figures")


def test_shape_space_triangles_stay_apart(tmp_path):
    """In shape-space.png each small triangle is its own connected set of light pixels: no stroke (corner
    joins included) bridges the gap to a neighbour. The shape triangle's outline is the largest light set;
    the corner labels lie outside its bounding box; everything else inside it is one small triangle."""
    F.fig_shape_space(tmp_path, tmp_path)
    light = np.asarray(Image.open(tmp_path / "shape-space.png").convert("RGB")).min(axis=2) > 60
    labels, k = ndimage.label(light, structure=np.ones((3, 3)))
    sizes = ndimage.sum(light, labels, range(1, k + 1))
    boxes = ndimage.find_objects(labels)
    outline = int(np.argmax(sizes))
    rows, cols = boxes[outline]
    inside = [i for i, (r, c) in enumerate(boxes) if i != outline
              and rows.start <= r.start and r.stop <= rows.stop and cols.start <= c.start and c.stop <= cols.stop]
    N = F.SHAPE_SPACE_N
    assert len(inside) == (N - 1) * (N - 2) // 2
