"""Rebuild the local Lean library, check axiom sets, and optionally replay its .olean declarations."""
import argparse
import json
import os
import re
import subprocess
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
CONFIG = json.loads((HERE / 'theorems.json').read_text(encoding='utf-8'))
ROOT = CONFIG['root']
MODULES = CONFIG['modules']
STANDARD = {'propext', 'Classical.choice', 'Quot.sound'}


def invoke(args, env):
    print('+', *args, flush=True)
    proc = subprocess.run(args, cwd=HERE, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    out = proc.stdout.decode('utf-8', errors='replace')
    print(out, end='', flush=True)
    if proc.returncode or re.search(r'PANIC|uncaught exception|declaration uses .sorry.|error:', out):
        raise SystemExit('Lean check failed in ' + args[-1])
    return out


def check_sources():
    expected = set(MODULES)
    actual = {p.stem for p in (HERE / 'Lean5').glob('*.lean')}
    if actual != expected or len(MODULES) != len(set(MODULES)) or ROOT not in MODULES:
        raise SystemExit('Unexpected list of Lean modules')
    for name in MODULES:
        src = (HERE / 'Lean5' / (name + '.lean')).read_text(encoding='utf-8-sig')
        code = re.sub(r'/-.*?-/|--[^\n]*', '', src, flags=re.S)
        if re.search(r'\b(sorry|admit|sorryAx|axiom|native_decide|extern|partial|unsafe|'
                     r'implemented_by|ofReduceBool|run_tac|run_cmd)\b', code):
            raise SystemExit('Unexpected construct in ' + name)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--packages', help='optional file of Lake overrides for preinstalled dependencies')
    p.add_argument('--replay', action='store_true', help='replay local declarations after the source build')
    p.add_argument('--workers', type=int, default=1, help='concurrent replay processes')
    p.add_argument('--audit-only', action='store_true', help='replay an existing build')
    opts = p.parse_args()
    if not 1 <= opts.workers <= 6:
        p.error('choose one to six replay workers')
    env = dict(os.environ)
    env.setdefault('LEAN_NUM_THREADS', '1')
    lake = ['lake'] + (['--packages=' + str(Path(opts.packages).resolve())] if opts.packages else [])
    lean = lake + ['env', 'lean', '-s32768']
    check_sources()
    if not opts.audit_only:
        for targets in CONFIG.get('prebuild', []):
            invoke(lake + ['build'] + ['+' + m for m in targets], env)
        invoke(lake + ['build', '+' + ROOT], env)
        report = invoke(lean + ['Reports.lean'], env)
        for decl in CONFIG['theorems']:
            regex = re.escape("'" + decl + "'") + r' depends on axioms:\s*\[([^\]]+)\]'
            m = re.search(regex, report)
            if not m or {s.strip() for s in m[1].split(',')} != STANDARD:
                raise SystemExit('Unexpected axiom set for ' + decl)
        print('Checked all', len(CONFIG['theorems']), 'public axiom reports.', flush=True)
    if opts.replay or opts.audit_only:
        def replay(module):
            report = invoke(lean + ['--run', 'Audit.lean', module], env)
            if re.findall(r'^OK (\w+) ', report, re.M) != [module] or 'SKIP ' in report:
                raise SystemExit('Replay did not finish for ' + module)
        with ThreadPoolExecutor(max_workers=opts.workers) as pool:
            list(pool.map(replay, MODULES))
        print('Replayed all', len(MODULES), 'project modules.', flush=True)
    print('Checks completed.', flush=True)


if __name__ == '__main__':
    main()
