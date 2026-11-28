"""Documentation source audit; no MkDocs or Isabelle dependency."""
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CONTENT = ROOT / 'docs/content'


def audit_docs():
    pages = sorted(CONTENT.rglob('*.md'))
    assert pages, f'No documentation pages under {CONTENT}'
    for page in pages:
        text = page.read_text(encoding='utf-8')
        assert text.startswith('# '), f'Missing top-level title: {page}'
    return dict(pages=len(pages))
