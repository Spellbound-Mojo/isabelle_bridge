"""Bounded I4 replay, declarations, locale CLI and independent mutation checks."""
import hashlib
import json
import os
from pathlib import Path
import sys
import tempfile

from isabelle import ROOT, ISOLATED_HOME, PINNED_ISABELLE
from proof_process import run_bounded
from test_exports import snapshot


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    output = ROOT / 'build/import'
    output.mkdir(parents=True, exist_ok=True)
    results = output / 'results.json'
    results.unlink(missing_ok=True)
    declaration_results = output / 'declarations.json'
    declaration_results.unlink(missing_ok=True)
    home = Path(os.environ.get('USER_HOME', Path.home())) / '.isabelle'
    home_before = snapshot(home)
    databases = {str(p): sha(p) for p in ISOLATED_HOME.rglob('HOL.db')}
    fixture_dir = ROOT / 'tests/fixtures/import'
    inputs = {str(p.relative_to(ROOT)): sha(p) for p in fixture_dir.rglob('*') if p.is_file()}
    for p in list((ROOT / 'thys').glob('*')) + [ROOT / 'src/import_tool.scala']:
        if p.is_file():
            inputs[str(p.relative_to(ROOT))] = sha(p)
    jobs = {}
    command = [sys.executable, str(ROOT / 'scripts/isabelle.py')]

    def bounded(name, *args, cwd=ROOT):
        jobs[name] = run_bounded(command + list(args), cwd=cwd,
            log=output / (name + '.log'), memory_mib=6144, timeout_seconds=300)

    def refuse(name, args, cwd, expected):
        # CLI failures must neither create result files nor alter existing ones.
        before = {p.name: sha(p) for p in cwd.iterdir() if p.is_file()}
        try:
            bounded(name, 'run', 'opentheory_import', *args, cwd=cwd)
        except RuntimeError as error:
            if len(error.args) != 2 or not isinstance(error.args[1], dict):
                raise
            jobs[name] = error.args[1]
        else:
            raise RuntimeError(f'{name}: invalid CLI input was accepted')
        if expected not in (output / (name + '.log')).read_text():
            raise RuntimeError(f'{name}: expected refusal {expected!r}; see {output / (name + ".log")}')
        after = {p.name: sha(p) for p in cwd.iterdir() if p.is_file()}
        if after != before:
            raise RuntimeError(f'{name}: refusal changed published files')

    try:
        bounded('component', 'build')
        bounded('rules', 'run', 'build', '-c', '-d', 'thys', '-d', 'tests/fixtures',
                '-j', '1', '-o', 'threads=2', 'Bridge_Import_Test')
        checks = json.loads(results.read_text())
        declaration_checks = json.loads(declaration_results.read_text())
        if not declaration_checks['passed']:
            raise RuntimeError('Incomplete declaration and locale tests')
        if checks['checked_sequents'] < 28 or checks['mutations_accepted'] + checks['mutations_refused'] != 400:
            raise RuntimeError('Incomplete Isabelle replay tests')
        with tempfile.TemporaryDirectory(prefix='cli-', dir=output) as tmp:
            cwd = Path(tmp)
            for case, source, mapping, locale in [
                ('Imported_Truth', 'truth.art', None, None),
                ('Imported_Mapped', 'mapped_refl.art', fixture_dir / 'Import_Mappings', None),
                ('Imported_Definition', 'new_definition.art', None, None),
                ('Imported_Locale', 'locale_definition.art', fixture_dir / 'Import_Locale_Mappings', 'source_model'),
            ]:
                args = ([] if mapping is None else ['-T', str(mapping)]) + (
                    [] if locale is None else ['-L', locale]) + [str(fixture_dir / source), case]
                bounded(case, 'run', 'opentheory_import', *args, cwd=cwd)
                report = json.loads((cwd / (case + '.json')).read_text())
                if not report['passed'] or report['release'] != PINNED_ISABELLE:
                    raise RuntimeError('Wrong CLI release or status')
                if report['locale'] != (locale or ''):
                    raise RuntimeError('Wrong CLI locale provenance')
                if sha(cwd / (case + '.art')) != sha(fixture_dir / source) or report['article_sha256'] != sha(fixture_dir / source):
                    raise RuntimeError('CLI article copy changed')
                if not (cwd / (case + '.thy')).is_file():
                    raise RuntimeError('Missing result theory')
            refuse('existing_output', [str(fixture_dir / 'evidence.art'), 'Imported_Truth'], cwd,
                   'Output already exists')
            refuse('late_failure', [str(fixture_dir / 'refuse/late_failure.art'), 'Refused_Late'], cwd,
                   'Build failed')
            refuse('hostile_mapping', ['-T', str(fixture_dir / 'Import_Hostile'),
                   str(fixture_dir / 'evidence.art'), 'Refused_Hostile'], cwd, 'Build failed')
            refuse('late_definition', [str(fixture_dir / 'new_definition_late.art'), 'Refused_Definition'],
                   cwd, 'unknown article command')
            refuse('missing_locale', ['-T', str(fixture_dir / 'Import_Locale_Mappings'),
                   str(fixture_dir / 'locale_definition.art'), 'Refused_Scope'], cwd, 'unmapped constant')
            refuse('erased_hypothesis', ['-T', str(fixture_dir / 'Import_Locale_Mappings'), '-L', 'source_model',
                   str(fixture_dir / 'locale_erased_hypothesis.art'), 'Refused_Hypothesis'],
                   cwd, 'published hypotheses mismatch')
        for relative, expected in inputs.items():
            if sha(ROOT / relative) != expected:
                raise RuntimeError(f'Input changed during tests: {relative}')
        if snapshot(home) != home_before:
            raise RuntimeError('Developer Isabelle home changed')
        if {str(p): sha(p) for p in ISOLATED_HOME.rglob('HOL.db')} != databases:
            raise RuntimeError('HOL database changed')
        report = dict(passed=True, release=PINNED_ISABELLE, checks=checks,
                      declarations=declaration_checks,
                      cli_successes=4, cli_refusals=6, unsupported_axiom_theory_refused=True,
                      jobs=jobs, sources_sha256=inputs, hol_databases_sha256=databases,
                      developer_home_unchanged=True)
        (output / 'report.json').write_text(json.dumps(report, indent=2) + '\n')
        print(json.dumps({k: v for k, v in report.items() if k not in ('jobs', 'sources_sha256')}, indent=2))
    finally:
        if {str(p): sha(p) for p in ISOLATED_HOME.rglob('HOL.db')} != databases:
            raise RuntimeError('HOL database changed during import tests')
        if snapshot(home) != home_before:
            raise RuntimeError('Developer Isabelle home changed')


if __name__ == '__main__':
    main()
