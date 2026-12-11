"""The animations in media/: a point moving along a closed path in shape space, and the triangle it stands for.

    parametrisation  left: the shape triangle with the moving point; right: the triangle with those
                     angles and its incircle (the same size in every frame)
    packing          left: the n = 4 region map (as figures/regions-n4.png, malfatti.maps.region_image) with
                     the moving point;
                     right: the triangle with its optimal packing of 4 discs (incircle + the best
                     allocation of 3 corner-chain discs, proved optimal in Lean), incircle as above

Output (media/)
    <name>.mp4   H.264 High@4.0, yuv420p (BT.709, tagged), +faststart, style.VIDEO_SIZE at style.VIDEO_FPS
    <name>.webm  VP9, the same frames
    <name>.gif   style.GIF_SIZE at style.GIF_FPS, rendered at that size (for the README), loops forever
All are seamless loops: frame k of N shows the path at s = k/N, and everything is periodic in s.

The paths
    A clover around the centre of shape space (the equilateral shape). In polar coordinates (rho, u)
    about the centre, rho in units of the side of the shape triangle,

        rho(u) = r0 + r1 cos 3 (u - u0),    0 <= u < 2 pi,

    traversed counterclockwise at constant speed (arc length in shape space), starting at a dip
    (u = u0 + 60 deg). It has the 3-fold symmetry of shape space (cyclic relabelling of A, B, C), so
    the three corners take turns.
    parametrisation  r0 = 0.15, r1 = 0.05, u0 = 90 deg: lobes towards the corners of shape space, so
                     each lobe makes one angle obtuse (up to 101.6 deg); smallest angle 32.1 deg; 15 s.
    packing          r0 = 0.14, r1 = 0.06, u0 = 30 deg: lobes towards the edge midpoints. Each lobe
                     starts in the 1+1+1 hexagon at the centre, crosses a 2+1+0 region, reaches into
                     a 3+0+0 region (smallest angle 18.4 deg) and comes back through the other 2+1+0
                     region; 18 s. The optimal packing jumps where the point crosses a boundary
                     (both arrangements have the same area there); nothing is interpolated.

The triangle panel
    Display orientation as everywhere (A bottom-left, B bottom-right, C top). One scale for the whole
    loop: the largest at which every frame fits with style.ANIMATION_MARGIN free. `anchor` says where
    the triangle sits: "box" (default) centres its bounding box in the panel, smoothed in time;
    "incircle" keeps the incircle in one place, so that the sides roll around it (a smaller picture:
    the packing loop then has an inradius of 58 px instead of 93 px at 1600 x 800).

Needs ffmpeg (with libx264 and libvpx-vp9) on the PATH, except for --stills.

Usage
    uv run python scripts/animations.py all                          # about 6 minutes
    uv run python scripts/animations.py packing [--out media/] [--no-gif] [--anchor incircle]
    uv run python scripts/animations.py packing --stills 0 0.25 0.5 --out /tmp/stills   # PNGs only
"""

from __future__ import annotations

import argparse
import math
import shutil
import subprocess
import tempfile
import time
from collections import Counter
from dataclasses import dataclass, replace
from functools import cached_property
from pathlib import Path

import numpy as np
from matplotlib.lines import Line2D
from matplotlib.patches import Circle

from malfatti import draw, style
from malfatti.draw import Panel, ShapeRaster, display_packing, display_vertices
from malfatti.maps import region_image, type_name
from malfatti.packings import best_allocation, optimum
from malfatti.shape import SHAPE_CORNERS, Triangle, xy_to_angles

MEDIA = Path(__file__).resolve().parents[1] / "media"
CENTRE = SHAPE_CORNERS.mean(0)                     # the equilateral shape
ARC_SAMPLES = 20000                                # resolution of the arc-length parametrisation


# --------------------------------------------------------------------------- paths in shape space

@dataclass(frozen=True)
class Clover:
    """rho(u) = r0 + r1 cos 3(u - u0) about the centre of shape space (units: side of the shape
    triangle; u0 in degrees), traversed at constant speed starting from u = u0 + start (degrees)."""

    r0: float
    r1: float
    u0: float
    start: float = 60.0

    def raw(self, u):
        """Points (..., 2) of shape space at the polar angles u (radians)."""
        u = np.asarray(u, dtype=float)
        rho = self.r0 + self.r1 * np.cos(3 * (u - math.radians(self.u0)))
        return CENTRE + rho[..., None] * np.stack([np.cos(u), np.sin(u)], axis=-1)

    @cached_property
    def _table(self):
        """Polar angle as a function of the arc-length fraction s, sampled (periodic)."""
        u = math.radians(self.u0 + self.start) + np.linspace(0, 2 * math.pi, ARC_SAMPLES + 1)
        p = self.raw(u)
        arc = np.concatenate([[0.0], np.cumsum(np.linalg.norm(np.diff(p, axis=0), axis=-1))])
        return arc / arc[-1], u

    def xy(self, s):
        """Points of the path at arc-length fractions s (any real s; period 1)."""
        sf, u = self._table
        return self.raw(np.interp(np.mod(s, 1.0), sf, u))

    def angles(self, s):
        """(alpha, beta, gamma) in radians at arc-length fractions s."""
        return xy_to_angles(self.xy(s))


# --------------------------------------------------------------------------- the two animations

@dataclass(frozen=True)
class Spec:
    """An animation: its path, duration, what the left panel shows ("plain" or "regions") and what the
    right panel shows (n = 0: the incircle only; n >= 1: the optimal packing of n discs)."""

    name: str
    path: Clover
    seconds: float
    left: str
    n: int
    anchor: str = "box"


SPECS = {
    "parametrisation": Spec("parametrisation", Clover(0.15, 0.05, 90.0), 15.0, "plain", 0, "box"),
    "packing": Spec("packing", Clover(0.14, 0.06, 30.0), 18.0, "regions", 4, "box"),
}


def triangle_at(xy) -> Triangle:
    """The triangle at a point of shape space."""
    return Triangle.from_angles(*xy_to_angles(np.asarray(xy, dtype=float)))


# --------------------------------------------------------------------------- placement of the triangle

BOX_SMOOTHING = 0.4      # seconds: standard deviation of the Gaussian that smooths the box centre in time


def placement(spec: Spec, w, h, samples=3600):
    """Scale (px per inradius) and the point of the plane (display coordinates, unit incircle at the
    origin) shown at the panel centre, as a function of s; every frame fits into the w x h panel with
    style.ANIMATION_MARGIN free. Returns (scale, centre(s)).

    "incircle": one centre for all frames (the incircle stays in place).
    "box": the centre of the triangle's bounding box, smoothed in time by a periodic Gaussian of
    BOX_SMOOTHING seconds (the box centre itself turns abruptly when the leftmost or rightmost vertex
    changes, e.g. when C passes above A)."""
    s = np.arange(samples) / samples
    V = np.array([display_vertices(triangle_at(p)) for p in spec.path.xy(s)])     # (samples, 3, 2)
    lo, hi = V.min(1), V.max(1)                                                   # per-frame boxes
    m = style.ANIMATION_MARGIN * min(w, h)
    if spec.anchor == "incircle":
        c = np.broadcast_to((lo.min(0) + hi.max(0)) / 2, lo.shape)
    elif spec.anchor == "box":
        f = np.fft.fftfreq(samples)                                   # cycles per sample
        sigma = BOX_SMOOTHING / spec.seconds * samples                # in samples
        c = np.fft.ifft(np.fft.fft((lo + hi) / 2, axis=0) * np.exp(-2 * (math.pi * f * sigma) ** 2)[:, None],
                        axis=0).real
    else:
        raise ValueError(spec.anchor)
    half = np.maximum(hi - c, c - lo).max(0)                          # largest extent from the centre
    scale = min((w - 2 * m) / (2 * half[0]), (h - 2 * m) / (2 * half[1]))
    ss = np.append(s, 1.0)
    cc = np.vstack([c, c[:1]])
    return scale, lambda q: np.stack([np.interp(np.mod(q, 1.0), ss, cc[:, k]) for k in range(2)], axis=-1)


# --------------------------------------------------------------------------- frames

class Scene:
    """A figure of W x H pixels: on the left an H x H panel of shape space (static raster, the path,
    the corner labels, the moving dot), on the right the triangle panel. `frame(s)` returns the RGB
    frame (H, W, 3) for the path parameter s."""

    def __init__(self, spec: Spec, W: int, H: int):
        self.spec, self.W, self.H = spec, W, H
        self.fig = fig = draw.figure(W, H)
        S = H
        # left: the raster (pixel-exact), with a vector panel on top in shape-space coordinates
        R = ShapeRaster(size=S)
        img = region_image(R, spec.n) if spec.left == "regions" else R.compose(np.zeros((S, S, 3)))
        fig.figimage(img, xo=0, yo=0, origin="upper", zorder=-10)     # below the axes
        L = R.L
        view = (-R.x0 / L, (S - R.x0) / L, -(S - R.ybase) / L, R.ybase / L)
        self.left = lp = Panel(fig, (0, 0, S, S), view, margin=0.0, unit=S / 1000)
        P = spec.path.xy(np.linspace(0, 1, 2001))
        lp.ax.add_line(Line2D(P[:, 0], P[:, 1], color=style.PATH, alpha=style.PATH_ALPHA,
                              linewidth=lp.px(style.PATH_WIDTH), solid_joinstyle="round", antialiased=True, zorder=3))
        for corner, label in zip(SHAPE_CORNERS, (r"$\alpha$", r"$\beta$", r"$\gamma$")):
            d = (corner - CENTRE) / np.linalg.norm(corner - CENTRE)
            lp.text(corner + 0.05 * d, label, style.CORNER_LABEL_SIZE)
        self.dot = Circle((0, 0), lp.px(style.DOT_RADIUS) / L, facecolor=style.DOT, edgecolor=style.DOT_EDGE,
                          linewidth=lp.px(style.DOT_EDGE_WIDTH), antialiased=True, zorder=5)
        lp.ax.add_patch(self.dot)
        # right: the triangle panel, fixed scale, view centred at the origin
        w = W - S
        self.scale, self.offset = placement(spec, w, H)
        half = (w / 2 / self.scale, H / 2 / self.scale)
        self.right = Panel(fig, (S, 0, w, H), (-half[0], half[0], -half[1], half[1]), margin=0.0,
                           unit=min(w, H) / 1000)

    def packing(self, T: Triangle):
        """What the right panel shows for the triangle T (a Packing; None for the incircle only)."""
        return optimum(T, self.spec.n) if self.spec.n >= 1 else None

    def frame(self, s: float) -> np.ndarray:
        """The RGB frame (H, W, 3) at the path parameter s (every packing drawn is checked first)."""
        xy = self.spec.path.xy(s)
        T = triangle_at(xy)
        self.dot.center = tuple(xy)
        ax = self.right.ax
        for a in list(ax.patches) + list(ax.collections) + list(ax.lines):
            a.remove()
        off = self.offset(s)
        P = self.packing(T)
        if P is None:
            self.right.discs([-off], [1.0])
        else:
            assert P.is_valid(1e-9), P
            C, r = display_packing(P)
            self.right.discs(C - off, r)
        self.right.polygon(display_vertices(T) - off)              # the outline on top of the discs
        self.fig.canvas.draw()
        return np.asarray(self.fig.canvas.buffer_rgba())[..., :3].copy()


# --------------------------------------------------------------------------- encoding

def ffmpeg() -> str:
    """The ffmpeg executable on the PATH; a clear error if there is none."""
    path = shutil.which("ffmpeg")
    if path is None:
        raise SystemExit("ffmpeg was not found on the PATH; it is needed to encode the animations "
                         "(install it, or use --stills to write PNG frames only)")
    return path


def run(cmd):
    """Run ffmpeg; on failure raise with its error output."""
    r = subprocess.run(cmd, check=False, stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE,
                       text=True)
    if r.returncode:
        raise RuntimeError(f"{' '.join(cmd)}\n{r.stderr}")


def render_master(spec: Spec, size, fps, path: Path):
    """Render all frames of one loop and write them losslessly (FFV1, RGB) to `path`."""
    W, H = size
    N = round(spec.seconds * fps)
    scene = Scene(spec, W, H)
    cmd = [ffmpeg(), "-y", "-loglevel", "error", "-f", "rawvideo", "-pix_fmt", "rgb24", "-s", f"{W}x{H}",
           "-r", str(fps), "-i", "-", "-c:v", "ffv1", "-level", "3", "-pix_fmt", "bgr0", str(path)]
    proc = subprocess.Popen(cmd, stdin=subprocess.PIPE)
    for k in range(N):
        proc.stdin.write(scene.frame(k / N).tobytes())
    proc.stdin.close()
    if proc.wait():
        raise RuntimeError("ffmpeg failed writing the master")
    return N


BT709 = ["-colorspace", "bt709", "-color_primaries", "bt709", "-color_trc", "bt709", "-color_range", "tv"]
TO_YUV = "scale=out_color_matrix=bt709:out_range=tv,format=yuv420p"


def encode_video(master: Path, out: Path):
    """MP4 (H.264) and WebM (VP9) from the lossless master."""
    run([ffmpeg(), "-y", "-loglevel", "error", "-i", str(master), "-vf", TO_YUV, *BT709,
         "-c:v", "libx264", "-preset", "slow", "-crf", "18", "-tune", "animation", "-level:v", "4.0",
         "-movflags", "+faststart",
         str(out.with_suffix(".mp4"))])
    run([ffmpeg(), "-y", "-loglevel", "error", "-i", str(master), "-vf", TO_YUV, *BT709,
         "-c:v", "libvpx-vp9", "-b:v", "0", "-crf", "30", "-deadline", "good", "-cpu-used", "2",
         "-row-mt", "1", "-threads", "2", str(out.with_suffix(".webm"))])


def encode_gif(master: Path, out: Path, tmp: Path):
    """GIF with one palette for the whole loop, no dithering (flat colours), looping forever."""
    pal = tmp / "palette.png"
    run([ffmpeg(), "-y", "-loglevel", "error", "-i", str(master), "-vf", "palettegen=max_colors=256:stats_mode=full",
         str(pal)])
    run([ffmpeg(), "-y", "-loglevel", "error", "-i", str(master), "-i", str(pal), "-lavfi",
         "paletteuse=dither=none:diff_mode=rectangle", "-loop", "0", str(out.with_suffix(".gif"))])


def make(spec: Spec, out: Path, video=True, gif=True):
    """Render and encode one animation into `out` (lossless masters in a temporary directory)."""
    out.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory() as td:
        tmp = Path(td)
        if video:
            t0 = time.time()
            N = render_master(spec, style.VIDEO_SIZE, style.VIDEO_FPS, tmp / "video.mkv")
            t1 = time.time()
            encode_video(tmp / "video.mkv", out / spec.name)
            print(f"  {spec.name}: {N} frames {style.VIDEO_SIZE[0]}x{style.VIDEO_SIZE[1]} rendered in {t1 - t0:.0f} s, "
                  f"encoded in {time.time() - t1:.0f} s")
        if gif:
            t0 = time.time()
            N = render_master(spec, style.GIF_SIZE, style.GIF_FPS, tmp / "gif.mkv")
            encode_gif(tmp / "gif.mkv", out / spec.name, tmp)
            print(f"  {spec.name}: GIF {N} frames {style.GIF_SIZE[0]}x{style.GIF_SIZE[1]} in {time.time() - t0:.0f} s")


# --------------------------------------------------------------------------- report

def describe(spec: Spec, samples=20000):
    """Smallest and largest angle along the path, and (for n >= 1) the share of time and the order
    of the optimal arrangements (labelled allocations, as (alpha, beta, gamma) chain counts)."""
    A = np.degrees(spec.path.angles(np.arange(samples) / samples))
    print(f"  {spec.name}: angles between {A.min():.2f} and {A.max():.2f} deg")
    if spec.n >= 1:
        allocs = [best_allocation(triangle_at(p).t, spec.n) for p in spec.path.xy(np.arange(samples) / samples)]
        share = Counter(type_name(a) for a in allocs)
        print("    time per type: " + ", ".join(f"{k} {v / samples:.1%}" for k, v in sorted(share.items())))
        runs = [[allocs[0], 1]]
        for a in allocs[1:]:
            if a == runs[-1][0]:
                runs[-1][1] += 1
            else:
                runs.append([a, 1])
        if len(runs) > 1 and runs[0][0] == runs[-1][0]:
            runs[0][1] += runs.pop()[1]
        fps_frames = spec.seconds * style.VIDEO_FPS / samples
        print(f"    {len(runs)} runs per loop; shortest {min(r[1] for r in runs) * fps_frames:.1f} frames at "
              f"{style.VIDEO_FPS} fps: " + " ".join(f"{''.join(map(str, a))}" for a, _ in runs))


def stills(spec: Spec, ss, out: Path, size):
    """PNG stills of single frames (for checking)."""
    out.mkdir(parents=True, exist_ok=True)
    scene = Scene(spec, *size)
    for s in ss:
        draw.save_rgb(scene.frame(s), out / f"{spec.name}-{s:.3f}.png")


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("animations", nargs="+", choices=[*SPECS, "all"])
    ap.add_argument("--out", type=Path, default=MEDIA, help="output directory (default: media/)")
    ap.add_argument("--stills", type=float, nargs="*", help="only write PNG stills at these s in [0, 1)")
    ap.add_argument("--anchor", choices=["incircle", "box"], help="override the triangle placement")
    ap.add_argument("--no-video", action="store_true")
    ap.add_argument("--no-gif", action="store_true")
    a = ap.parse_args()
    names = list(SPECS) if "all" in a.animations else a.animations
    for name in names:
        spec = SPECS[name]
        if a.anchor:
            spec = replace(spec, anchor=a.anchor)
        describe(spec)
        if a.stills is not None:
            stills(spec, a.stills, a.out, style.VIDEO_SIZE)
        else:
            make(spec, a.out, video=not a.no_video, gif=not a.no_gif)


if __name__ == "__main__":
    main()
