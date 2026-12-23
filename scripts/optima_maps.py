"""Pixel maps of the greedy packing's contact type over shape space, n = 3..6 (the empirical optima
classification: scripts/sweep_optima.py checks on a grid that no contact graph beats the greedy packing).

Per pixel: the literal greedy packing of n discs (malfatti.packings.greedy), its labelled recipe (which
region each disc went into) and its contact type, and the margin f = log r_last - log r_next >= 0
between the last disc placed and the largest disc left out. The labelled packing changes exactly where
f = 0 (the two swap), so the distance to a boundary is f / |grad f|, with the gradient taken from the
neighbouring pixels on the same side.

Usage
    uv run python scripts/optima_maps.py compute [--n 3 4 5 6] [--size 1024] [--cache DIR]
"""

import argparse
import math
import sys
import time
from pathlib import Path

import numpy as np

from malfatti.draw import ShapeRaster
from malfatti.graphs import class_of, contact_classes
from malfatti.packings import greedy
from malfatti.shape import Triangle

sys.path.insert(0, str(Path(__file__).resolve().parent))
from sweep_optima import greedy_edges

CACHE = Path(".optima-maps")


def disc_names(regions, perm=(0, 1, 2)):
    """A name for each disc of a greedy packing, saying where it sits, with corners and sides relabelled
    by `perm`: "I" (incircle), "c<X><j>" (j-th chain disc of corner X), "g<s>[a|b]" (gap disc on side s
    between discs a and b), "t[a|b|c]" (disc between three discs). A gap disc between two discs on the
    bisector of one corner (the incircle and a chain disc, or two chain discs) has a mirror image on the
    other side of that corner with the same radius, and the greedy order between the two is a tie; its
    side is written "*" so that both count as the same arrangement."""
    names, on_bisector = [], []
    for reg in regions:
        if reg[0] == "start":
            names.append("I")
            on_bisector.append({0, 1, 2})
        elif reg[0] == "corner":
            names.append(f"c{perm[reg[1]]}{reg[3]}")
            on_bisector.append({reg[1]})
        elif reg[0] == "gap":
            a, b = reg[2], reg[3]
            side = "*" if on_bisector[a] & on_bisector[b] else perm[reg[1]]
            names.append(f"g{side}[{'|'.join(sorted((names[a], names[b])))}]")
            on_bisector.append(set())
        else:
            names.append(f"t[{'|'.join(sorted(names[k] for k in reg[1:]))}]")
            on_bisector.append(set())
    return names


def recipe_key(regions):
    """The labelled arrangement: the sorted names of its discs (independent of the placement order)."""
    return tuple(sorted(disc_names(regions)))


def type_key(regions):
    """The arrangement up to relabelling the corners (and with mirror-image gap discs identified)."""
    from malfatti.shape import S3

    return min(tuple(sorted(disc_names(regions, p))) for p in S3)


def recipe_summary(regions):
    """(chain discs per corner (3,), gap discs, triple discs)."""
    counts = [sum(1 for r in regions if r[0] == "corner" and r[1] == X) for X in range(3)]
    return counts, sum(1 for r in regions if r[0] == "gap"), sum(1 for r in regions if r[0] == "triple")


TWIN = 1e-12      # candidates within this relative radius of the last disc are its mirror image


def compute(n, size, cache: Path):
    """recipe id (int, -1 where not computed), contact type index, margin f, recipes; cached as npz."""
    f = cache / f"greedy_n{n}_{size}.npz"
    if f.exists():
        z = np.load(f, allow_pickle=True)
        return z["rid"], z["ctype"], z["margin"], list(z["recipes"])
    R = ShapeRaster(size=size)
    todo = (R.cover > 0) | (R.edge < 6 * size / 1000 + 2)
    rid = np.full((size, size), -1)
    ctype = np.full((size, size), -1)
    margin = np.full((size, size), np.nan)
    classes, types, recipes, index = contact_classes(n), {}, [], {}
    t0 = time.time()
    for i, j in zip(*np.nonzero(todo)):
        T = Triangle.from_angles(*R.angles[i, j])
        P = greedy(T, n)
        key = recipe_key(P.info["regions"])
        if key not in index:
            index[key] = len(recipes)
            recipes.append(P.info["regions"])
        rid[i, j] = index[key]
        if key not in types:
            cls = class_of(greedy_edges(P), n)
            types[key] = next(k for k, c in enumerate(classes) if c.graph.faces == cls.graph.faces)
        ctype[i, j] = types[key]
        last = P.discs[-1].radius
        nxt = next(d.radius for d in P.info["candidates"] if d.radius < last * (1 - TWIN))
        margin[i, j] = math.log(last) - math.log(nxt)
    print(f"  n={n}: {todo.sum()} pixels in {time.time() - t0:.0f} s, {len(recipes)} labelled recipes, "
          f"{len(set(types.values()))} contact types", flush=True)
    cache.mkdir(parents=True, exist_ok=True)
    np.savez_compressed(f, rid=rid, ctype=ctype, margin=margin, recipes=np.array(recipes, dtype=object))
    return rid, ctype, margin, recipes


def boundary_distance(rid, margin):
    """Distance in pixels to the nearest change of recipe, to first order: f / |grad f|, each partial
    derivative from the neighbours with the same recipe (one-sided where the other side differs)."""
    grads = []
    for ax in (0, 1):
        fwd = np.roll(margin, -1, ax) - margin
        bwd = margin - np.roll(margin, 1, ax)
        same_f = np.roll(rid, -1, ax) == rid
        same_b = np.roll(rid, 1, ax) == rid
        g = np.where(same_f & same_b, (fwd + bwd) / 2, np.where(same_f, fwd, np.where(same_b, bwd, 0.0)))
        grads.append(np.nan_to_num(g))
    norm = np.hypot(*grads)
    return np.where(norm > 0, margin / np.maximum(norm, 1e-300), np.inf)


# --------------------------------------------------------------------------- colours and figure

CHAIN_RAMP = (0.30, 0.92)       # chain-only types: magma from the most spread out to all in one corner
GAP_HUES = {1: ("#2EC4B6", "#80ED99", "#4CC9F0", "#B8F2E6"),     # types with one gap disc
            2: ("#A0C4FF", "#C8B6FF", "#7AA2F7", "#D0E8FF")}     # two gap discs
LEGEND_MIN_SHARE = 1e-4         # types covering less of the shape triangle are left out of the legend


def arrangement_types(rid, recipes, inside):
    """Per pixel the index of its arrangement type (`type_key`), and per type: its key, summary (sorted
    chain counts, gap discs, triple discs), share of the shape triangle and one labelled recipe."""
    keys = [type_key(r) for r in recipes]
    uniq = sorted(set(keys))
    of_rid = np.array([uniq.index(k) for k in keys] + [-1])     # rid -1 (not computed) -> -1
    tmap = of_rid[rid]
    info = []
    for t, k in enumerate(uniq):
        regions = recipes[keys.index(k)]
        counts, gaps, triples = recipe_summary(regions)
        share = ((tmap == t) & inside).sum() / inside.sum()
        info.append({"key": k, "summary": (tuple(sorted(counts, reverse=True)), gaps, triples), "share": share})
    return tmap, info


def type_colours(n, info):
    """Colour per type: chain-only types on the magma ramp from the most spread out to all in one corner
    (n <= 4: exactly style.REGION_COLOURS, keyed by the longest chain, as in figures/regions-n*.png);
    types with gap discs in cool hues. Returns the colours and the legend order."""
    from matplotlib import colormaps
    from matplotlib.colors import to_hex

    from malfatti import style

    chain = sorted((d["summary"][0], t) for t, d in enumerate(info) if d["summary"][1:] == (0, 0))
    out = {}
    for k, (counts, t) in enumerate(chain):
        if n <= 4:
            out[t] = style.REGION_COLOURS[counts[0]]
        else:
            x = CHAIN_RAMP[0] + (CHAIN_RAMP[1] - CHAIN_RAMP[0]) * k / max(len(chain) - 1, 1)
            out[t] = to_hex(colormaps["magma"](x))
    other = sorted((t for t, d in enumerate(info) if d["summary"][1:] != (0, 0)),
                   key=lambda t: (sum(info[t]["summary"][1:]), info[t]["share"] < LEGEND_MIN_SHARE,
                                  [-c for c in info[t]["summary"][0]]))
    used = {}
    for t in other:
        g = min(sum(info[t]["summary"][1:]), max(GAP_HUES))
        out[t] = GAP_HUES[g][used.get(g, 0) % len(GAP_HUES[g])]
        used[g] = used.get(g, 0) + 1
    legend = [t for _, t in reversed(chain)] + other
    return out, [t for t in legend if info[t]["share"] >= LEGEND_MIN_SHARE]


def map_image(R, rid, tmap, margin, colours):
    from matplotlib.colors import to_rgb

    from malfatti import style

    rgb = np.zeros(rid.shape + (3,))
    for t, c in colours.items():
        rgb[tmap == t] = to_rgb(c)
    dist = boundary_distance(np.where(R.inside, rid, -2), margin)   # outside pixels never count as the same side
    w = style.REGION_BOUNDARY_WIDTH * R.size / 1000
    a = np.clip(w / 2 + 0.5 - dist, 0, 1)[..., None]
    return R.compose(rgb + a * (np.array(to_rgb(style.REGION_BOUNDARY)) - rgb))


def representative_angles(R, tmap, t):
    """A typical shape of type t: among the pixels at least half as far from every other type (and from
    the triangle's edge) as the furthest one, the one whose smallest angle is largest."""
    from scipy.ndimage import distance_transform_edt

    d = distance_transform_edt((tmap == t) & R.inside)
    core = d >= 0.5 * d.max()
    score = np.where(core, R.angles.min(-1), -np.inf)
    i, j = np.unravel_index(np.argmax(score), score.shape)
    return R.angles[i, j]


def figure_optima(n, size, cache, out):
    """The map, cropped to the shape triangle, with a legend below: for each type, the greedy packing at
    its most central shape and a bar in the type's colour."""
    from matplotlib.patches import Rectangle

    from malfatti import draw

    rid, _, margin, recipes = compute(n, size, cache)
    R = ShapeRaster(size=size)
    tmap, info = arrangement_types(rid, recipes, R.inside)
    colours, order = type_colours(n, info)
    img = map_image(R, rid, tmap, margin, colours)
    top = int(R.ybase - R.L * math.sqrt(3) / 2 - 0.03 * size)
    bottom = int(R.ybase + 0.03 * size)
    img = img[top:bottom]
    per_row = 4
    cell = size // per_row
    rows = -(-len(order) // per_row)
    ch = int(cell * 0.95)
    fig = draw.figure(size, img.shape[0] + rows * ch)
    fig.figimage(img, xo=0, yo=rows * ch, origin="upper")
    bar_h = max(4, round(0.012 * size))
    for k, t in enumerate(order):
        r, c = divmod(k, per_row)
        x0 = c * cell + (size - per_row * cell) // 2
        if r == rows - 1:                                   # centre the last row
            x0 += (per_row - (len(order) - r * per_row)) * cell // 2
        y0 = img.shape[0] + r * ch
        T = Triangle.from_angles(*representative_angles(R, tmap, t))
        P = greedy(T, n)
        p = draw.Panel(fig, (x0, y0, cell, ch - 2 * bar_h), draw.triangle_view(T), margin=0.10)
        p.packing_in_triangle(P)
        bw = cell * 3 // 5
        bar = draw.Panel(fig, (x0 + (cell - bw) // 2, y0 + ch - 2 * bar_h, bw, bar_h), (0, bw / bar_h, 0, 1), margin=0)
        bar.ax.add_patch(Rectangle((0, 0), bw / bar_h, 1, facecolor=colours[t], edgecolor="none", clip_on=False))
    path = draw.save(fig, out / f"optima-n{n}.png")
    print(f"  wrote {path}:")
    for t in order:
        d = info[t]
        print(f"    {'+'.join(map(str, d['summary'][0]))} + {d['summary'][1]} gap + {d['summary'][2]} triple"
              f"  {d['share']:.3%}  {colours[t]}  {' '.join(d['key'])}")
    return path


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("what", choices=["compute", "figures"])
    ap.add_argument("--out", type=Path, default=Path(__file__).resolve().parents[1] / "figures")
    ap.add_argument("--n", type=int, nargs="+", default=[3, 4, 5, 6])
    ap.add_argument("--size", type=int, default=1024)
    ap.add_argument("--cache", type=Path, default=CACHE)
    a = ap.parse_args()
    for n in a.n:
        if a.what == "figures":
            figure_optima(n, a.size, a.cache, a.out)
            continue
        _, ctype, _, _ = compute(n, a.size, a.cache)
        inside = ShapeRaster(size=a.size).inside
        types, counts = np.unique(ctype[inside], return_counts=True)
        print(f"  n={n} types (index: share of pixels): " +
              ", ".join(f"{t}: {c / inside.sum():.2%}" for t, c in zip(types, counts)))


if __name__ == "__main__":
    main()
