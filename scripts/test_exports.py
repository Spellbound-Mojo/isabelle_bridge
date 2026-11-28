"""Check the native export reader; --hol also rebuilds and checks the HOL gate.

This is development test support, not the opentheory_export article interface.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time

from isabelle import ROOT


def snapshot(path):
    """Detect writes to the developer's Isabelle home, including file contents."""
    if not path.exists():
        return None
    return [(str(p.relative_to(path)), p.lstat().st_mtime_ns,
             os.readlink(p) if p.is_symlink() else
             hashlib.sha256(p.read_bytes()).hexdigest() if p.is_file() else None)
            for p in sorted(path.rglob('*'))]


def run(*args):
    subprocess.run([sys.executable, str(ROOT / 'scripts/isabelle.py'), *args],
                   cwd=ROOT, check=True)


def scala_test(mode):
    run('run', 'scala', '-e',
        f'isabelle.isabelle_bridge.Export_Reader_Test.main(Array("{mode}"))')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--hol', action='store_true')
    args = parser.parse_args()
    developer_home = Path(os.environ.get('USER_HOME', Path.home())) / '.isabelle'
    before = snapshot(developer_home)
    try:
        run('build')
        run('run', 'build', '-f', '-o', 'threads=4', '-o', 'export_theory=false',
            '-d', 'tests/fixtures', 'Bridge_Reader_Test')
        scala_test('missing')
        start = time.monotonic()
        # This export build also builds the HOL parent with export_theory.
        scala_test('build')
        scala_test('fixture')
        export_build_and_fixture_seconds = time.monotonic() - start
        if args.hol:
            # Read that same database without another build: a default build
            # here could replace the very exports the test is meant to check.
            scala_test('HOL')
            path = ROOT / 'build/hol-reader.json'
            report = json.loads(path.read_text())
            report['export_build_and_fixture_test_seconds'] = export_build_and_fixture_seconds
            path.write_text(json.dumps(report, indent=2) + '\n')
    finally:
        if snapshot(developer_home) != before:
            raise RuntimeError(f'Developer Isabelle home changed: {developer_home}')
    print('Export reader integration and home isolation: passed', flush=True)


if __name__ == '__main__':
    main()
