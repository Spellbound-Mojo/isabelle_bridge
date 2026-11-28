"""Read component version and pinned Isabelle release for the MkDocs theme."""
from pathlib import Path
import re
import sys
import tomllib

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / 'scripts'))
from docs_contract import audit_docs


def on_config(config):
    pixi = tomllib.loads((ROOT / 'pixi.toml').read_text(encoding='utf-8'))
    pinned = re.search(r"^PINNED_ISABELLE = '([^']+)'", (ROOT / 'scripts' / 'isabelle.py').read_text(encoding='utf-8'), re.M)
    config.extra['version'] = pixi['workspace']['version']
    config.extra['platform'] = pinned[1]
    return config


def on_pre_build(config):
    audit_docs()
