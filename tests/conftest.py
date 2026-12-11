import importlib.util
import math
import sys
from pathlib import Path

import numpy as np
import pytest

from malfatti import Triangle

SCRIPTS = Path(__file__).resolve().parents[1] / "scripts"


def random_triangles(k, seed=0, min_angle=1e-3):
    """k random shapes, uniform in the angles, every angle >= min_angle (radians)."""
    rng = np.random.default_rng(seed)
    out = []
    while len(out) < k:
        w = rng.dirichlet([1, 1, 1]) * math.pi
        if w.min() >= min_angle:
            out.append(Triangle.from_angles(*w))
    return out


def load_script(name):
    """The module scripts/<name>.py, loaded from its path (the scripts are not a package)."""
    spec = importlib.util.spec_from_file_location(f"scripts.{name}", SCRIPTS / f"{name}.py")
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module          # dataclasses look their module up here
    spec.loader.exec_module(module)
    return module


@pytest.fixture
def shapes():
    return [Triangle.equilateral(), Triangle.from_degrees(30, 70), Triangle.from_degrees(100, 50),
            Triangle.isosceles(math.radians(10)), Triangle.from_degrees(20, 25)]
