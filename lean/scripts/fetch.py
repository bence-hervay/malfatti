#!/usr/bin/env python3
"""Fetch the compiled proofs for ten or sixteen discs, instead of building them for hours, and put the theorem together.

    python3 scripts/fetch.py 10                  n <= 10, checked by Lean's kernel (459 MB, 1.4 GB unpacked)
    python3 scripts/fetch.py 16                  n <= 16, with native_decide (0.4 MB, 14 MB unpacked)

    python3 scripts/fetch.py 10 --replay 3       also check 3 random units again with leanchecker
    python3 scripts/fetch.py 10 --replay all     all of them: then nothing in the download has to be trusted (about 2 CPU hours)
    python3 scripts/fetch.py 16 --rerun 3        also build 3 random units again from their sources (about 20 minutes each)
    python3 scripts/fetch.py 16 --rerun T8_0     also build this unit again

Run it from lean/, after `lake exe cache get`. The steps:

1. `lake build` for the theory and the checker that the proof uses (nothing to do after a full `lake build`).
2. Download the archive from the GitHub release, compare its SHA-256 with the one below, unpack it into .lake/proofs/.
3. Compare the checker that the units were built with to the one here. Lean does not notice such a difference.
4. Compile the rest (`N10/Main.lean` or `N16/{Ends,Triangle,Corner,Gap,Main}.lean`) and `Ten.lean` or `Sixteen.lean`, and look at the
   axioms of the theorem: the three standard ones for ten discs, and for sixteen also one for each unit and 7 that no unit is missing.

The units are Lean's own compiled files (.olean): `lean` wrote them after it had accepted the theorems in
`N10/Units` and `N16/Units`. For ten discs `--replay` sends the proofs through the kernel once more. For sixteen
discs that would not say much, because the result of `native_decide` is an axiom there; `--rerun` does the
computation again.

--archive FILE uses a file that is already here. --jobs N does N units at the same time (default 1). --lock FILE
runs each Lean process under `flock FILE`.
Python 3.8 or later, standard library only. Exits 1 on the first failed step.
"""
import argparse
import hashlib
import json
import os
import random
import re
import shutil
import subprocess
import sys
import tarfile
import time
import urllib.request
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PROOFS = ROOT / ".lake/proofs"
RELEASE = "https://github.com/bence-hervay/malfatti/releases/download/discs-16/"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
SETUP = {
    10: dict(archive="malfatti-10-discs-lean-4.34.1.tar.xz",
             sha256="b6e61e78c787bb1a14e9519a33e8796be47bb0895790bddd7d3c2830c8a9b5da",
             needs=["Modules.Cores.Packed.Main", "Packed"], rest=["N10/Main"], top="Ten", theorem="greedyIsOptimal_ten"),
    16: dict(archive="malfatti-16-discs-lean-4.34.1.tar.xz",
             sha256="e185c314c364aea08d086943a712cc688e3af80e6cff0afaf71872491fbe98c8",
             needs=["Modules.Cores.Run", "Checker"], rest=["N16/Ends", "N16/Triangle", "N16/Corner", "N16/Gap", "N16/Main"],
             top="Sixteen", theorem="greedyIsOptimal_sixteen"),
}


def fail(text):
    sys.exit(f"FAILED: {text}")


def sha256(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for block in iter(lambda: f.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()


def download(url, path):
    print(f"downloading {url}", flush=True)
    part = path.with_suffix(".part")
    with urllib.request.urlopen(url) as r, open(part, "wb") as f:
        total, got, said = int(r.headers.get("Content-Length") or 0), 0, time.time()
        for block in iter(lambda: r.read(1 << 20), b""):
            f.write(block)
            got += len(block)
            if time.time() - said > 10:
                print(f"  {got / 1e6:.0f} of {total / 1e6:.0f} MB", flush=True)
                said = time.time()
    part.replace(path)


class Lean:
    """Lean with the settings of this project, the compiled checker, and the fetched files."""

    def __init__(self, lock):
        self.lock = ["flock", lock] if lock else []

    def lake(self, *args):
        p = subprocess.run(self.lock + ["lake", *args], cwd=ROOT, capture_output=True, text=True)
        if p.returncode:
            fail(f"lake {' '.join(args)}\n{(p.stdout + p.stderr)[-3000:]}")
        return p.stdout

    def prepare(self):
        self.env = {**os.environ, "LEAN_PATH": f"{PROOFS}:{self.lake('env', 'printenv', 'LEAN_PATH').strip()}"}
        self.bin = Path(self.lake("env", "lean", "--print-prefix").strip()) / "bin"
        lib = ROOT / ".lake/build/lib"
        order = [lib / "libmalfatti_Checker.so"] + [
            lib / f"lean/malfatti_Packed_{x}.so" for x in ("Check", "Certify", "Parts", "Prove")]
        self.libs = [f"--load-dynlib={x}" for x in order if x.exists()]

    def run(self, *args):
        p = subprocess.run(self.lock + [str(self.bin / args[0]), *args[1:]], cwd=ROOT, env=self.env,
                           capture_output=True, text=True)
        return p.returncode, p.stdout + p.stderr

    def compile(self, name, out):
        """Compiles `name`.lean; the .olean is only written if Lean accepts everything in it."""
        out.parent.mkdir(parents=True, exist_ok=True)
        code, text = self.run("lean", *self.libs, "-DmaxSynthPendingDepth=3", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
                              f"--root={ROOT}", "-o", str(out), f"{name}.lean")
        if code or "sorry" in text:
            fail(f"{name}.lean (exit code {code})\n{text[-3000:]}")
        return text


def pick(which, units):
    if which == "all":
        return units
    if which.isdigit():
        return random.sample(units, min(int(which), len(units)))
    names = which.split(",")
    for x in names:
        if x not in units:
            fail(f"there is no unit {x}")
    return names


def each(jobs, units, work, what):
    """Runs `work` for all units and says how long each of them took."""
    def timed(u):
        t = time.time()
        work(u)
        return u, time.time() - t
    with ThreadPoolExecutor(jobs) as pool:
        for i, (u, t) in enumerate(pool.map(timed, units), 1):
            print(f"  [{i}/{len(units)}] {u} {what}: ok ({t:.0f} s)", flush=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("discs", type=int, choices=sorted(SETUP))
    ap.add_argument("--replay", metavar="UNITS", help="a number, names separated by commas, or all")
    ap.add_argument("--rerun", metavar="UNITS", help="the same")
    ap.add_argument("--archive", type=Path)
    ap.add_argument("--jobs", type=int, default=1)
    ap.add_argument("--lock")
    a = ap.parse_args()
    n, s, lean = a.discs, SETUP[a.discs], Lean(a.lock)
    here = PROOFS / f"N{n}"

    print(f"lake build {' '.join(s['needs'])}", flush=True)
    lean.lake("build", *s["needs"])
    lean.prepare()

    PROOFS.mkdir(parents=True, exist_ok=True)
    archive = a.archive or PROOFS / s["archive"]
    if not archive.exists():
        download(RELEASE + s["archive"], archive)
    if sha256(archive) != s["sha256"]:
        fail(f"{archive} has another SHA-256 than expected; delete it and try again")
    print("archive ok, unpacking", flush=True)
    if here.exists():
        shutil.rmtree(here)
    with tarfile.open(archive, "r:xz") as t:
        t.extractall(PROOFS, **({"filter": "data"} if hasattr(tarfile, "data_filter") else {}))
    manifest = json.loads((PROOFS / "manifest.json").read_text())

    for name, digest in manifest["imports"].items():
        if sha256(ROOT / ".lake/build/lib/lean" / name) != digest:
            fail(f"{name} is not the one that the units were built with; use the commit of the release")
    units = sorted(p.stem for p in (ROOT / f"N{n}/Units").glob("*.lean"))
    if units != sorted(p.stem for p in (here / "Units").glob("*.olean")):
        fail("the units in the archive are not the ones in the sources")
    print(f"{len(units)} units, built with the same checker as here\n", flush=True)

    for name in s["rest"]:
        lean.compile(name, PROOFS / f"{name}.olean")
    text = lean.compile(s["top"], PROOFS / f"{s['top']}.olean")
    m = re.search(rf"'Malfatti\.Statement\.{s['theorem']}' depends on axioms: \[(.*?)\]", text, re.S)
    if not m:
        fail(f"no axioms found\n{text[-2000:]}")
    axioms = {x.strip() for x in m.group(1).split(",")}
    native = axioms - STANDARD
    uses = units + [f"end{k}" for k in range(10, 17)] if n == 16 else []
    expected = {f"Malfatti.Cores.N16.{x}._native.native_decide.ax_1_1" for x in uses}
    if native != expected:
        fail(f"{len(native - expected)} unexpected axioms, {len(expected - native)} missing: {sorted(native ^ expected)[:5]}")
    print(f"Malfatti.Statement.{s['theorem']} is accepted by Lean.")
    print(f"  axioms: {', '.join(sorted(STANDARD & axioms))}" + (f", and {len(native)} from native_decide" if native else ""), flush=True)

    if a.replay:
        def replay(u):
            code, text = lean.run("leanchecker", f"N{n}.Units.{u}")
            if code:
                fail(f"leanchecker N{n}.Units.{u} (exit code {code})\n{text[-2000:]}")
        print("\nleanchecker:")
        chosen = pick(a.replay, units)
        if a.replay == "all" and n == 10:
            for t in ("Masks", "States", "T", "C", "G", "Main"):
                code, text = lean.run("leanchecker", f"N{n}.{t}")
                if code:
                    fail(f"leanchecker N{n}.{t} (exit code {code})\n{text[-2000:]}")
                print(f"  N{n}.{t}: ok", flush=True)
        each(a.jobs, chosen, replay, "replayed")
    if a.rerun:
        print("\nfrom the sources:")
        each(a.jobs, pick(a.rerun, units), lambda u: lean.compile(f"N{n}/Units/{u}", PROOFS / f"rerun/{u}.olean"),
             "built again")
        shutil.rmtree(PROOFS / "rerun")


if __name__ == "__main__":
    main()
