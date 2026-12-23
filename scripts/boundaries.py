"""Which boundaries of the optima maps are straight?

A boundary is where two candidates for the last disc have the same radius. Every radius depends on one corner only, so with
t = tan((pi - X)/4) at the corner X there are four kinds of boundary:

    same disc at two corners                 t_X = t_Y              straight in the angles and in the logarithms
    two discs at the same corner             t_X = constant         straight in the angles
    chain discs i, j at two corners          t_X^i = t_Y^j          straight in the logarithms
    a gap disc and another disc, two corners                        straight in neither

"In the logarithms" means: -log t_A : -log t_B : -log t_C as barycentric coordinates instead of alpha : beta : gamma.
The boundaries are computed from these equations; `check` compares the arrangements with the literal greedy algorithm.

Usage
    uv run python scripts/boundaries.py [--n 6] [--check 20000]

Output
    figures/boundaries.png         the boundaries in the angles, coloured by kind
    media/boundaries.{gif,mp4,webm}  from the angles to the logarithms and back, every bend drawn BEND times larger
    data/boundaries.tsv            how far each kind bends away from its chords
"""

import argparse
import math
import subprocess
import sys
import tempfile
from pathlib import Path

import numpy as np
from matplotlib.backends.backend_agg import FigureCanvasAgg

from malfatti import draw, style
from malfatti.packings import greedy
from malfatti.shape import Triangle, angles_to_xy

sys.path.insert(0, str(Path(__file__).resolve().parent))
from animations import encode_gif, encode_video, ffmpeg

ROOT = Path(__file__).resolve().parents[1]
SIZE = 1024
VIDEO_SIZE, GIF_SIZE = 1024, 640
HOLD, MOVE = 1.2, 1.6           # seconds
BEND = 5
KINDS = {                       # kind -> colour
    "both": "#FFFFFF",
    "angles": "#00D3F3",
    "logs": "#FF8904",
    "neither": "#FF2056",
}
LINE_WIDTH = 4.5                # px per 1000 px


def candidates(depth):
    """The discs of one corner: name -> (number of copies, log radius as a function of t)."""
    out = {}
    for j in range(1, depth + 1):
        out["chain", j] = 1, lambda t, j=j: 2 * j * np.log(t)
        out["gap", j] = 2, lambda t, j=j: 2 * j * np.log(t) - 2 * np.log(1 + t)
    out["gap in gap", 1] = 2, lambda t: 2 * np.log(t / (1 + 2 * t))             # between the incircle and the gap disc
    out["gap in gap", 2] = 2, lambda t: 2 * np.log(t / (2 + t))                 # between the gap disc and the chain disc
    out["triple", 1] = 2, lambda t: -np.log(4 * (1 + 1 / t + 1 / t ** 2))       # between all three
    return out


def tan_quarter(angle):
    return np.tan((math.pi - angle) / 4)


def larger(angles, cands, value, eps=1e-9):
    """Number of discs (with the incircle) whose log radius is larger than `value`."""
    t = tan_quarter(angles)
    return 1 + sum(m * (f(t[:, X]) > value + eps) for m, f in cands.values() for X in range(3))


def boundaries(n, points=6000):
    """The boundaries between the greedy arrangements of n discs: list of (kind, name, angles (k, 3))."""
    cands = candidates(n)
    x = np.linspace(0, math.pi, points + 2)[1:-1]
    out = []

    def add(kind, name, angles, value, copies):
        ok = (angles > 1e-6).all(1)
        g = larger(np.where(ok[:, None], angles, math.pi / 3), cands, value)
        ok &= (g < n) & (n < g + copies)
        edges = np.flatnonzero(np.diff(np.concatenate([[0], ok.astype(int), [0]])))
        out.extend((kind, name, angles[a:b]) for a, b in zip(edges[::2], edges[1::2]) if b - a > 2)

    names = list(cands)
    for i, c in enumerate(names):
        mc, fc = cands[c]
        for d in names[i:]:
            md, fd = cands[d]
            if c != d:                                                          # two discs at the same corner
                h = fc(tan_quarter(x)) - fd(tan_quarter(x))
                for k in np.flatnonzero(h[:-1] * h[1:] < 0):
                    lo, hi = x[k], x[k + 1]
                    for _ in range(60):
                        mid = (lo + hi) / 2
                        s = fc(tan_quarter(mid)) - fd(tan_quarter(mid))
                        lo, hi = (mid, hi) if s * h[k] > 0 else (lo, mid)
                    for X in range(3):
                        ang = np.zeros((points, 3))
                        ang[:, X], ang[:, (X + 1) % 3], ang[:, (X + 2) % 3] = lo, x, math.pi - lo - x
                        add("angles", (c, d), ang, fc(tan_quarter(lo)), mc + md)
            v = fc(tan_quarter(x))                                              # solve fd(y) = v, fd decreases with y
            lo, hi = np.zeros_like(x), np.full_like(x, math.pi)
            for _ in range(52):
                mid = (lo + hi) / 2
                up = fd(tan_quarter(mid)) > v
                lo, hi = np.where(up, mid, lo), np.where(up, hi, mid)
            y = lo
            kind = "both" if c == d else "logs" if c[0] == d[0] == "chain" else "neither"
            for X in range(3):
                for Y in range(3):
                    if X != Y and (c != d or X < Y):
                        ang = np.repeat((math.pi - x - y)[:, None], 3, axis=1)
                        ang[:, X], ang[:, Y] = x, y
                        add(kind, (c, d), ang, v, mc + md)
    return out


def check(n, samples, seed=0):
    """The n largest candidates have the radii of the literal greedy packing; returns the largest difference."""
    cands, worst = candidates(n), 0.0
    for a in np.random.default_rng(seed).dirichlet((1, 1, 1), samples) * math.pi:
        r = sorted((math.exp(f(tan_quarter(a[X]))) for m, f in cands.values() for X in range(3) for _ in range(m)),
                   reverse=True)[:n - 1]
        P = greedy(Triangle.from_angles(*a), n)
        g = np.sort(np.asarray(P.radii))[::-1]
        worst = max(worst, np.abs(g[1:] / g[0] - r).max())
    return worst


def positions(angles, logs):
    """Points of the shape triangle; logs = 0: the angles, 1: the logarithms, in between: a mixture."""
    b = angles / math.pi
    w = -np.log(tan_quarter(angles))
    return angles_to_xy(math.pi * ((1 - logs) * b + logs * w / w.sum(1, keepdims=True)))


def bow(p):
    """Offsets of the points from the chord between the ends, as vectors."""
    e = p[-1] - p[0]
    e = e / np.linalg.norm(e)
    q = p - p[0]
    return q - (q @ e)[:, None] * e


def exaggerated(p, factor=BEND):
    """The same curve with its distance from the chord multiplied."""
    return p + (factor - 1) * bow(p)


def figure(curves, size=SIZE):
    """curves: list of (kind, points). A square picture like the region maps."""
    L = style.MAP_TRIANGLE * size
    x0, ybase = (size - L) / 2, size / 2 - L * math.sqrt(3) / 4
    fig = draw.figure(size, size)
    ax = fig.add_axes((0, 0, 1, 1))
    ax.set(xlim=(0, size), ylim=(0, size))
    ax.axis("off")
    to = lambda p: (x0 + L * p[:, 0], ybase + L * p[:, 1])
    width = lambda w: w * size / 1000 * 72 / fig.dpi
    corners = np.array([[0, 0], [1, 0], [0.5, math.sqrt(3) / 2], [0, 0]])
    for kind in reversed(KINDS):
        for k, p in curves:
            if k == kind:
                ax.plot(*to(p), color=KINDS[kind], lw=width(LINE_WIDTH), solid_capstyle="round", solid_joinstyle="round")
    ax.plot(*to(corners), color=style.SHAPE_OUTLINE, lw=width(style.SHAPE_OUTLINE_WIDTH), alpha=0.45, solid_joinstyle="miter")
    return fig


def thin(p, step=20):
    """Fewer points for the video frames, with both ends."""
    return np.concatenate([p[:-1:step], p[-1:]])


def animate(B, size, fps, path):
    """From the angles to the logarithms and back, as a lossless loop."""
    smooth = lambda x: x * x * x * (10 - 15 * x + 6 * x * x)
    hold, move = round(HOLD * fps), round(MOVE * fps)
    logs = [0.0] * hold + [smooth(k / move) for k in range(move)] + [1.0] * hold + [smooth(1 - k / move) for k in range(move)]
    cmd = [ffmpeg(), "-y", "-loglevel", "error", "-f", "rawvideo", "-pix_fmt", "rgba", "-s", f"{size}x{size}",
           "-r", str(fps), "-i", "-", "-pix_fmt", "bgr0", "-c:v", "ffv1", str(path)]
    with subprocess.Popen(cmd, stdin=subprocess.PIPE) as pipe:
        frames = {}
        for x in logs:
            if x not in frames:
                fig = figure([(k, exaggerated(positions(thin(p), x))) for k, _, p in B], size)
                FigureCanvasAgg(fig).draw()
                frames[x] = bytes(fig.canvas.buffer_rgba())
            pipe.stdin.write(frames[x])
        pipe.stdin.close()
    if pipe.returncode:
        raise RuntimeError("ffmpeg failed")


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--n", type=int, default=6)
    ap.add_argument("--check", type=int, default=20000, help="number of random shapes for the comparison with greedy")
    ap.add_argument("--still", action="store_true", help="no animation")
    ap.add_argument("--out", type=Path, default=ROOT)
    a = ap.parse_args()
    if a.check:
        print(f"n = {a.n}: largest difference from the greedy radii on {a.check} shapes: {check(a.n, a.check):.1e}")
    B = boundaries(a.n)
    draw.save(figure([(k, positions(p, 0)) for k, _, p in B]), a.out / "figures/boundaries.png")
    pixels, rows = style.MAP_TRIANGLE * SIZE, []
    for kind in KINDS:
        here = [p for k, _, p in B if k == kind]
        row = [kind, len(here)]
        for logs in (0, 1):
            curves = [positions(p, logs) for p in here]
            bows = [np.linalg.norm(bow(q), axis=1).max() for q in curves]
            row += [max(bows) * pixels, max(h / np.linalg.norm(q[-1] - q[0]) for h, q in zip(bows, curves))]
        rows.append(row)
        print("  {}: {} pieces; largest bend {:.3f} px ({:.2%} of the length) in the angles, {:.3f} px ({:.2%}) in the "
              "logarithms".format(*row))
    with open(a.out / "data/boundaries.tsv", "w") as f:
        f.write(f"straight_in\tpieces\tangles_bend_px_at_{SIZE}\tangles_bend_over_chord\tlogs_bend_px_at_{SIZE}\t"
                "logs_bend_over_chord\n")
        f.writelines("{}\t{}\t{:.3f}\t{:.5f}\t{:.3f}\t{:.5f}\n".format(*row) for row in rows)
    if not a.still:
        with tempfile.TemporaryDirectory() as tmp:
            tmp, out = Path(tmp), a.out / "media/boundaries"
            animate(B, VIDEO_SIZE, style.VIDEO_FPS, tmp / "video.mkv")
            encode_video(tmp / "video.mkv", out)
            animate(B, GIF_SIZE, style.GIF_FPS, tmp / "gif.mkv")
            encode_gif(tmp / "gif.mkv", out, tmp)


if __name__ == "__main__":
    main()
