#!/usr/bin/env python3
"""Check the Lean proof from a checkout: build it, screen the sources, audit the compiled libraries.

    python3 scripts/check.py [--no-build] [--leanchecker] [--six] [--ten] [--jobs N] [--lock FILE]      (from lean/)

1. `lake build` (skip with --no-build), which compiles every module and prints the axioms of the main
   theorems (the `#print axioms` lines of `Results.lean`).
2. A screen of the sources in Definitions/, Modules/, Results/ (comments removed) for constructs that could
   bypass the kernel or hide a gap: `sorry`, `admit`, `native_decide`, `decide +native`, `ofReduceBool`,
   axiom/opaque/unsafe/partial declarations, `extern`, `implemented_by`, `skipKernelTC`, metaprograms
   (`elab`, `macro`, `syntax`, `run_cmd`, `#eval`, ...) and any `set_option` other than `maxHeartbeats`,
   `maxRecDepth` and `Elab.async` (the order of the work). The imports of `Definitions` must be Mathlib or
   `Definitions`, and `Modules` must not import `Results`.
   Checker/ and Packed/ are the programs that check the cores (Modules/Cores). They import no Mathlib, and the
   same words are forbidden there, with the exceptions in EXCEPTIONS: the files that only make proposals may
   be partial, and in Packed/, which is only evaluated by the kernel, compiled code may replace a definition.
3. `lake env lean scripts/Audit.lean`: the audit of every compiled constant (see that file).
4. With --leanchecker: Lean's independent checker `leanchecker`, which replays the compiled declarations of a
   module in the kernel, once per module (about 15 minutes on two vCPUs; the largest module, Classify, needs
   about 2.5 GiB of private memory and up to about 3.5 GiB resident).

--six does the same for six discs (`Six.lean` and its certificates, Modules/General/Certs/N6), which are otherwise
skipped: it builds and screens them, and compares the axioms that `Six.lean` prints with the three standard ones.

--ten does the same for ten discs (`Ten.lean` and its certificates, N10/): it builds them, compares the axioms, and with
--leanchecker replays them. For sixteen discs, and for ten discs without building them, see scripts/fetch.py.

--jobs N lets leanchecker replay N modules at the same time (default 1; allow 3.5 GB of memory for each).

--lock FILE runs each Lean process under `flock FILE`, to take turns with other Lean jobs on a shared machine.
Python 3.8 or later, standard library only. Exits 1 on the first failed step.
"""
import argparse
import re
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LIBS = ("Definitions", "Modules", "Results")
SIX = ROOT / "Modules/General/Certs/N6"            # only with --six
PROGRAMS = ("Checker", "Packed")

FORBIDDEN = [
    (r"\bsorry\b", "sorry"), (r"\badmit\b", "admit"), (r"native_decide", "native_decide"),
    (r"decide\s*\+\s*native", "decide +native"), (r"ofReduceBool|ofNat_reduceBool", "ofReduceBool"),
    (r"^\s*((private|protected|noncomputable)\s+)*axiom\b", "axiom declaration"),
    (r"\bopaque\b", "opaque"), (r"\bunsafe\b", "unsafe"), (r"\bpartial\b", "partial"),
    (r"@\[\s*extern|\bextern\b", "extern"), (r"implemented_by", "implemented_by"),
    (r"skipKernelTC|debug\.skipKernelTC", "skipKernelTC"),
    (r"^\s*(local\s+|scoped\s+)?(elab|macro|syntax|macro_rules|elab_rules|notation|infix|infixl|infixr|prefix|postfix)\b",
     "metaprogram or notation"),
    (r"\brun_cmd\b|\brun_elab\b|\brun_meta\b|#eval\b|\binitialize\b|\bbuiltin_initialize\b", "metaprogram"),
]
ALLOWED_OPTIONS = {"maxHeartbeats", "maxRecDepth", "Elab.async", "exponentiation.threshold"}
EXCEPTIONS = {
    "Checker/Propose.lean": {"partial"}, "Packed/Certify.lean": {"partial"}, "Packed/Prove.lean": {"partial", "import of Lean"},
    "Packed/Check.lean": {"implemented_by", "metaprogram or notation"},     # `#n` is notation for a number literal
}


def lean_files(six=False):
    if six:
        return [ROOT / "Six.lean"] + sorted(SIX.glob("*.lean"))
    files = [ROOT / f"{lib}.lean" for lib in LIBS + PROGRAMS]
    for lib in LIBS + PROGRAMS:
        files += [f for f in sorted((ROOT / lib).rglob("*.lean")) if f.parent != SIX]
    return files


def module_name(path):
    return ".".join(path.relative_to(ROOT).with_suffix("").parts)


def strip_comments(src):
    """Remove `--` line comments and (nested) `/- -/` block comments, keeping line breaks; string literals are
    kept as they are (none of the screened words appear in the strings of this project)."""
    out, i, depth, n = [], 0, 0, len(src)
    while i < n:
        if depth == 0 and src.startswith('"', i):
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            out.append(src[i:j + 1])
            i = j + 1
        elif src.startswith("/-", i):
            depth += 1
            i += 2
        elif depth > 0 and src.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth == 0 and src.startswith("--", i):
            j = src.find("\n", i)
            i = n if j < 0 else j
        else:
            if depth == 0 or src[i] == "\n":
                out.append(src[i])
            i += 1
    return "".join(out)


def screen(files):
    bad = []
    for f in files:
        code = strip_comments(f.read_text())
        mod = module_name(f)
        fine = EXCEPTIONS.get(str(f.relative_to(ROOT)), set())
        for ln, line in enumerate(code.splitlines(), 1):
            for pat, what in FORBIDDEN:
                if re.search(pat, line) and what not in fine:
                    bad.append(f"{f.relative_to(ROOT)}:{ln}: {what}: {line.strip()}")
            for opt in re.findall(r"set_option\s+([\w.]+)", line):
                if opt not in ALLOWED_OPTIONS:
                    bad.append(f"{f.relative_to(ROOT)}:{ln}: set_option {opt}")
            m = re.match(r"\s*import\s+([\w.]+)", line)
            if m:
                imp = m.group(1).split(".")[0]
                if mod.startswith("Definitions") and imp not in ("Mathlib", "Definitions"):
                    bad.append(f"{f.relative_to(ROOT)}:{ln}: Definitions imports {m.group(1)}")
                if mod.startswith("Modules") and imp == "Results":
                    bad.append(f"{f.relative_to(ROOT)}:{ln}: Modules imports {m.group(1)}")
                if mod.startswith(PROGRAMS):
                    if imp not in PROGRAMS and f"import of {imp}" not in fine:
                        bad.append(f"{f.relative_to(ROOT)}:{ln}: import of {m.group(1)}")
                elif imp not in ("Mathlib",) + LIBS + (PROGRAMS if mod.startswith("Modules.Cores") else ()):
                    bad.append(f"{f.relative_to(ROOT)}:{ln}: import of {m.group(1)}")
    return bad


def run(cmd, lock, echo=True):
    full = (["flock", lock] if lock else []) + cmd
    if echo:
        print("$ " + " ".join(full), flush=True)
    t0 = time.time()
    res = subprocess.run(full, cwd=ROOT, capture_output=True, text=True)
    return res.returncode, res.stdout + res.stderr, time.time() - t0


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--no-build", action="store_true", help="skip `lake build`")
    ap.add_argument("--leanchecker", action="store_true", help="also run leanchecker on every module")
    ap.add_argument("--six", action="store_true", help="also check six discs")
    ap.add_argument("--ten", action="store_true", help="also check ten discs")
    ap.add_argument("--jobs", type=int, default=1, help="number of modules that leanchecker replays at the same time")
    ap.add_argument("--lock", help="run each Lean process under `flock LOCK`")
    a = ap.parse_args()

    if not a.no_build:
        code, out, dt = run(["lake", "build"], a.lock)
        print("\n".join(line for line in out.splitlines() if not line.startswith("trace")
                        and ("axioms" in line or "warning" in line or "error" in line or "Build" in line)))
        if code != 0:
            sys.exit(f"lake build failed ({dt:.0f} s)")
        print(f"build ok ({dt:.0f} s)\n")

    files = lean_files() + (lean_files(six=True) if a.six else [])
    bad = screen(files)
    if bad:
        sys.exit("source screen FAILED:\n" + "\n".join(bad))
    print(f"source screen ok: {len(files)} files\n")

    code, out, dt = run(["lake", "env", "lean", "scripts/Audit.lean"], a.lock)
    print(out.strip())
    if code != 0 or "audit passed" not in out:
        sys.exit(f"audit FAILED ({dt:.0f} s)")
    print(f"audit ok ({dt:.0f} s)\n")

    for wanted, lib in ((a.six, "Six"), (a.ten, "Ten")):
        if not wanted:
            continue
        # `lake build` replays the messages of a finished build, so this also works with --no-build
        code, out, dt = run(["lake", "build", lib], a.lock)
        line = f"'Malfatti.Statement.greedyIsOptimal_{lib.lower()}' depends on axioms: [propext, Classical.choice, Quot.sound]"
        if code != 0 or line not in out:
            sys.exit(f"{lib.lower()} discs FAILED ({dt:.0f} s)\n{out[-2000:]}")
        print(f"{lib.lower()} discs ok ({dt:.0f} s)\n")

    if a.leanchecker:
        # the root modules declare nothing (checked by the audit); `leanchecker Modules` would replay the whole
        # library at once, since it reads a module name as a prefix
        mods = [module_name(f) for f in files if module_name(f) not in LIBS + PROGRAMS]
        if a.ten:
            mods += [module_name(f) for f in [ROOT / "Ten.lean"] + sorted((ROOT / "N10").rglob("*.lean"))]
        t0 = time.time()
        print(f"$ lake env leanchecker <module>, for {len(mods)} modules", flush=True)
        with ThreadPoolExecutor(a.jobs) as pool:
            results = pool.map(lambda m: run(["lake", "env", "leanchecker", m], a.lock, echo=False), mods)
            for k, (m, (code, out, dt)) in enumerate(zip(mods, results), 1):
                if code != 0:
                    pool.shutdown(wait=False, cancel_futures=True)
                    sys.exit(f"leanchecker FAILED on {m} (exit code {code}):\n{out}")
                print(f"  [{k}/{len(mods)}] {m}: ok ({dt:.0f} s)", flush=True)
        print(f"leanchecker ok: {len(mods)} modules ({time.time() - t0:.0f} s)\n")
    print("all checks passed")


if __name__ == "__main__":
    main()
