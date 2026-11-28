"""Build certified generated cases, translate, and compare with the reference."""
import os
from pathlib import Path
import subprocess
import sys

from isabelle import ROOT
from test_exports import run, snapshot


def main():
    developer_home = Path(os.environ.get('USER_HOME', Path.home())) / '.isabelle'
    before = snapshot(developer_home)
    try:
        run('build')
        # Reuse HOL's existing exports. The child session's sources determine
        # when it needs rebuilding; do not force a fresh HOL build for this gate.
        run('run', 'build', '-o', 'threads=4', '-o', 'export_theory',
            '-d', 'tests/fixtures', 'Bridge_Translation_Test')
        run('run', 'scala', '-e',
            'isabelle.isabelle_bridge.Translation_Corpus.main(Array())')
        subprocess.run([sys.executable, 'tests/reference_translation.py'], cwd=ROOT, check=True)
    finally:
        if snapshot(developer_home) != before:
            raise RuntimeError(f'Developer Isabelle home changed: {developer_home}')
    print('Translation gate and home isolation: passed', flush=True)


if __name__ == '__main__':
    main()
