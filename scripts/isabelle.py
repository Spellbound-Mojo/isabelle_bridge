"""Run the pinned Isabelle with this component, in an isolated Isabelle user home.

Usage:
    python scripts/isabelle.py check      # the installed Isabelle is the pinned release
    python scripts/isabelle.py build      # register the component and build its Scala module
    python scripts/isabelle.py run ARGS   # run `isabelle ARGS` in the isolated home

Isabelle keeps heaps, build databases, and registered components in its user
home (ISABELLE_HOME_USER, derived from HOME). Every command here runs with
HOME and USER_HOME set to .cache/isabelle-home and inherited Isabelle
settings reinitialized, so the developer's own ~/.isabelle is never read or
written, and a session built with export options never replaces the
developer's heaps.
"""
import os
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PINNED_ISABELLE = 'Isabelle2025-2'
PINNED_AFP = 'cf95142a5a3433062dd5e2bbb5c37725d3aacb06'  # AFP's Isabelle2025-2 release branch
ISOLATED_HOME = ROOT / '.cache' / 'isabelle-home'


def isabelle(*args, check=True, capture=False):
    ISOLATED_HOME.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, HOME=str(ISOLATED_HOME), USER_HOME=str(ISOLATED_HOME))
    # Isabelle may be invoked from an already initialized Isabelle shell.
    # Reinitialize settings with our home instead of inheriting that shell's.
    env.pop('ISABELLE_SETTINGS_PRESENT', None)
    return subprocess.run(['isabelle', *args], env=env, check=check, text=True,
                          capture_output=capture)


def check(report=True):
    version = isabelle('version', capture=True).stdout.strip()
    if version != PINNED_ISABELLE:
        sys.exit(f'Isabelle is {version!r}; this repository pins {PINNED_ISABELLE!r}')
    if report:
        print(f'{version}: ok')


def build():
    check()
    isabelle('components', '-u', str(ROOT))
    isabelle('scala_build')
    print('component built')


def main():
    if len(sys.argv) < 2:
        sys.exit(__doc__)
    command, args = sys.argv[1], sys.argv[2:]
    if command == 'check':
        check()
    elif command == 'build':
        build()
    elif command == 'run':
        check(report=False)
        sys.exit(isabelle(*args, check=False).returncode)
    else:
        sys.exit(__doc__)


if __name__ == '__main__':
    main()
