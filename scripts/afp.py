"""Fetch and verify the pinned AFP exclusion fixture; never update an existing checkout."""
import subprocess

from isabelle import ROOT, PINNED_AFP

URL = 'https://github.com/isabelle-prover/mirror-afp-2025-2.git'
CHECKOUT = ROOT / '.cache/afp-2025-2'
ENTRY = 'thys/AnselmGod'


def git(*args, capture=False):
    return subprocess.run(['git', '-C', str(CHECKOUT), *args], check=True,
                          text=True, capture_output=capture).stdout


def verify():
    if git('rev-parse', 'HEAD', capture=True).strip() != PINNED_AFP:
        raise RuntimeError(f'AFP checkout must be at {PINNED_AFP}: {CHECKOUT}')
    if git('status', '--porcelain', '--untracked-files=all', '--', ENTRY, capture=True):
        raise RuntimeError(f'AFP fixture has local modifications: {CHECKOUT / ENTRY}')
    if not (CHECKOUT / ENTRY / 'ROOT').is_file():
        raise RuntimeError(f'AFP fixture is missing: {CHECKOUT / ENTRY}')
    return CHECKOUT / ENTRY


def fetch():
    if not CHECKOUT.exists():
        CHECKOUT.mkdir(parents=True)
        git('init', '--quiet')
        git('remote', 'add', 'origin', URL)
        git('fetch', '--depth=1', '--filter=blob:none', 'origin', PINNED_AFP)
        git('sparse-checkout', 'set', ENTRY)
        git('checkout', '--detach', 'FETCH_HEAD')
    return verify()


if __name__ == '__main__':
    print(f'AFP {PINNED_AFP}: {fetch()}')
