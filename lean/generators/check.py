"""Regenerate every generated Lean file and compare it with the committed one.

    python generators/check.py            regenerate into a temporary directory and compare (exit 1 on a difference)
    python generators/check.py --write    regenerate in place

| generator                    | writes                                                                      |
|------------------------------|-----------------------------------------------------------------------------|
| handelman/gen_lean_4040.py   | Modules/Comparison/MalfattiChainCerts.lean, Modules/Comparison/ChainCerts/  |
| handelman/gen_lean_4041.py   | Modules/Comparison/MalfattiGapCerts.lean, Modules/Comparison/GapCerts/      |
| handelman/gen_lean_4043.py   | Modules/Comparison/MalfattiIntersticeCerts.lean, .../IntersticeCerts/       |
| apex/gen4042_lean.py         | Modules/Comparison/Config/ApexCert/                                         |
| cert4012.py                  | Modules/Comparison/Config/Cert4012.lean                                     |
| casetree.py                  | Modules/CaseTree/CertTable.lean                                             |
| general/gen_tables.py        | Modules/General/TableData.lean                                              |
| general/gen_certs.py         | Modules/General/Certs/                                                      |
| goldberg.py --lean           | the right-hand side of `goldberg_certificate` in Modules/Comparison/Goldberg.lean |

The three Handelman emitters start from the exact certificates stored in handelman/data/ (the LP search that found
them, handelman/type40*_certs.py, is not rerun here). The others compute their certificates from scratch.
general/gen_certs.py uses floating point to find them, so with another version of numpy they can come out slightly
different; they are then just as valid.
Needs sympy, numpy and scipy (for example `uv run --with sympy python generators/check.py` from lean/).
"""
import argparse
import filecmp
import os
import subprocess
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
LEAN = os.path.dirname(HERE)

# (script, generated directories, generated single files), paths relative to the Lean project
EMITTERS = [
    ('handelman/gen_lean_4040.py', ['Modules/Comparison/ChainCerts'], ['Modules/Comparison/MalfattiChainCerts.lean']),
    ('handelman/gen_lean_4041.py', ['Modules/Comparison/GapCerts'], ['Modules/Comparison/MalfattiGapCerts.lean']),
    ('handelman/gen_lean_4043.py', ['Modules/Comparison/IntersticeCerts'],
     ['Modules/Comparison/MalfattiIntersticeCerts.lean']),
    ('apex/gen4042_lean.py', ['Modules/Comparison/Config/ApexCert'], []),
    ('cert4012.py', [], ['Modules/Comparison/Config/Cert4012.lean']),
    ('casetree.py', [], ['Modules/CaseTree/CertTable.lean']),
    ('general/gen_tables.py', [], ['Modules/General/TableData.lean']),
    ('general/gen_certs.py', [f'Modules/General/Certs/N{n}' for n in (1, 2, 3, 4, 5)], []),
]
GOLDBERG_LEAN = 'Modules/Comparison/Goldberg.lean'


def run(script, *args):
    t0 = time.time()
    res = subprocess.run([sys.executable, os.path.join(HERE, script), *args], cwd=os.path.dirname(
        os.path.join(HERE, script)), capture_output=True, text=True)
    if res.returncode != 0:
        sys.exit(f"{script} failed:\n{res.stdout}\n{res.stderr}")
    print(f"  {script} {' '.join(args)}: {time.time() - t0:.0f} s", flush=True)
    return res.stdout


def goldberg_block(text):
    """(start, end) of the right-hand side of `goldberg_certificate` in the Lean file."""
    i = text.index('lemma goldberg_certificate')
    start = text.index('\n    = ', i) + len('\n    = ')
    end = text.index(' := by', start)
    return start, end - 1 if text[end - 1] == '\n' else end


def goldberg_generated():
    out = run('goldberg.py', '--lean').splitlines()
    k = next(i for i, line in enumerate(out) if line.startswith('Handelman certificate:'))
    return '\n'.join(out[k + 1:]).strip()


def compare(tmp):
    bad = []
    for script, dirs, files in EMITTERS:
        run(script, '--out', tmp)
        for d in dirs:
            new, old = sorted(os.listdir(os.path.join(tmp, d))), sorted(os.listdir(os.path.join(LEAN, d)))
            if new != old:
                bad.append(f"{d}: files differ: generated {new}, committed {old}")
            files = files + [os.path.join(d, f) for f in new if f in old]
        for f in files:
            if not filecmp.cmp(os.path.join(tmp, f), os.path.join(LEAN, f), shallow=False):
                bad.append(f"{f}: content differs")
            else:
                print(f"    identical: {f}")
    text = open(os.path.join(LEAN, GOLDBERG_LEAN)).read()
    s, e = goldberg_block(text)
    if goldberg_generated() != text[s:e]:
        bad.append(f"{GOLDBERG_LEAN}: goldberg_certificate differs")
    else:
        print(f"    identical: the certificate in {GOLDBERG_LEAN}")
    return bad


def write():
    for script, _, _ in EMITTERS:
        run(script, '--out', LEAN)
    path = os.path.join(LEAN, GOLDBERG_LEAN)
    text = open(path).read()
    s, e = goldberg_block(text)
    with open(path, 'w') as f:
        f.write(text[:s] + goldberg_generated() + text[e:])


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--write', action='store_true', help='regenerate the files in place')
    if ap.parse_args().write:
        write()
        sys.exit(0)
    with tempfile.TemporaryDirectory() as tmp:
        bad = compare(tmp)
    if bad:
        print("DIFFERENCES:\n" + "\n".join(bad))
        sys.exit(1)
    print("ok: every generated file is reproduced byte for byte")
