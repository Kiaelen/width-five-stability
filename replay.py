#!/usr/bin/env python3
"""Compile the five-column proof with a prebuilt mathlib v4.24.0, from scratch.

Only Python's standard library is used. The object directory must be new
so the compiler cannot import a proof object left over from an earlier run.
"""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time


ROOT = Path(__file__).resolve().parent
SOURCE = ROOT / 'Lean5'
VERSION = '4.24.0'
THEOREMS = """
isGreatest formula twelve_by_five one_third period_eight minimal
structural optimal_structure unique_partition thresholdSharp joint_stability
full_channels Saturated.joint saturated_iff saturated_forced fixed_deficit_upper
fixed_deficit_attainment fixed_deficit_channels at_optimum before_impossible
least_start refined_stability matching_iff whole_matching doubled_span_iff
cone_bound optimal_rays
""".split()


def ensure(ok, message):
    if not ok:
        raise SystemExit(message)


def dependencies():
    modules = []
    active = set()

    def visit(name):
        if name in modules:
            return
        ensure(name not in active, f'Import cycle at {name}')
        active.add(name)
        p = SOURCE / (name + '.lean')
        text = p.read_text(encoding='utf-8')
        for dep in re.findall(r'^import (Z[A-Za-z0-9_]+)\s*$', text, re.M):
            visit(dep)
        active.remove(name)
        modules.append(name)

    visit('ZRays')
    ensure(len(modules) == 39, 'Expected 39 local modules.')
    ensure(set(modules) == {p.stem for p in SOURCE.glob('*.lean')},
           'The source tree does not match the transitive imports of ZRays.')
    return modules


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--mathlib', type=Path, required=True,
                        help='Root of a built checkout of mathlib v4.24.0')
    parser.add_argument('--lean', default='lean',
                        help='Lean 4.24.0 executable (default: lean on PATH)')
    parser.add_argument('--build', type=Path,
                        help='New output folder (default: a fresh .proof-* folder here)')
    parser.add_argument('--audit', action='store_true',
                        help='Replay the rebuilt declarations using Lean.Replay in a fresh kernel')
    args = parser.parse_args()

    modules = dependencies()
    lib = args.mathlib.resolve()
    expected_pin = (ROOT / 'lean-toolchain').read_text(encoding='utf-8').strip()
    ensure((lib / 'lean-toolchain').read_text(encoding='utf-8').strip() == expected_pin,
           f'The mathlib checkout must target {expected_pin}.')
    libdir = Path('.lake/build/lib/lean')
    ensure((lib / libdir / 'Mathlib').is_dir(), 'Build mathlib or fetch its cache first.')
    packages = [p / libdir for p in sorted((lib / '.lake/packages').iterdir())
                if (p / libdir).is_dir()]
    exe = shutil.which(args.lean)
    ensure(exe, f'Lean executable unavailable: {args.lean}')
    exe = str(Path(exe).absolute())
    version = subprocess.check_output([exe, '--version'], cwd=ROOT,
                                      encoding='utf-8').strip()
    ensure('version ' + VERSION + ',' in version, f'Unexpected Lean: {version}')
    print(version, flush=True)

    if args.build is None:
        build = Path(tempfile.mkdtemp(dir=ROOT, prefix='.proof-'))
    else:
        build = args.build.resolve()
        build.mkdir(parents=True, exist_ok=False)
    print(f'Fresh objects and logs in {build}', flush=True)

    env = os.environ.copy()
    env['LEAN_NUM_THREADS'] = '1'
    env['LEAN_PATH'] = os.pathsep.join(map(str, [build, lib / libdir] + packages))
    start = time.monotonic()
    reports = {}
    for idx, name in enumerate(modules, 1):
        source = name + '.lean'
        target = build / (name + '.olean')
        cmd = [exe, '-j1', '-s32768', '-DwarningAsError=true', '-o', str(target), source]
        print(f'[{idx:02}/{len(modules)}] {source}', flush=True)
        run = subprocess.run(cmd, cwd=SOURCE, env=env, stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT, encoding='utf-8', errors='replace')
        (build / (name + '.log')).write_text(run.stdout, encoding='utf-8')
        if run.stdout:
            print(run.stdout, end='', flush=True)
        ensure(run.returncode == 0 and target.is_file(), f'Lean failed on {source}.')
        for theorem, names in re.findall(
                r"'WidthFive\.([^']+)' depends on axioms: \[([^\]]*)\]", run.stdout):
            reports[theorem] = {n.strip() for n in names.split(',')}

    expected = {'propext', 'Classical.choice', 'Quot.sound'}
    for theorem in THEOREMS:
        ensure(reports.get(theorem) == expected,
               f'Unexpected or missing axiom report for WidthFive.{theorem}.')
    print(f'PASS: {len(modules)} modules and {len(THEOREMS)} theorem reports '
          f'in {time.monotonic() - start:.1f} seconds.')
    if args.audit:
        # Sibling modules may independently generate the same equation lemma.
        # Always start from exactly the imports of the module being replayed.
        total = 0
        for idx, name in enumerate(modules, 1):
            print(f'[audit {idx:02}/{len(modules)}] {name}', flush=True)
            cmd = [exe, '-j1', '-s32768', '-DwarningAsError=true', '--run', 'Audit.lean', name]
            run = subprocess.run(cmd, cwd=ROOT, env=env, stdout=subprocess.PIPE,
                                 stderr=subprocess.STDOUT, encoding='utf-8', errors='replace')
            (build / (name + '.audit.log')).write_text(run.stdout, encoding='utf-8')
            print(run.stdout, end='', flush=True)
            found = re.fullmatch(r'OK (\w+) \((\d+) checked, 0 unsafe or partial skipped\)',
                                 run.stdout.strip())
            ensure(run.returncode == 0 and found and found[1] == name,
                   f'Replay failed or skipped declarations in {name}.')
            total += int(found[2])
        print(f'PASS: replayed {total} declaration entries in {len(modules)} modules.')


if __name__ == '__main__':
    main()
