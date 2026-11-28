"""I3.1 native recording/reading gate; --fields also checks HOL.Fields.

Development support only: this does not emit tier-2 articles. Proof recording
options belong to the separate fixture sessions, never the existing HOL heap.
"""
import argparse
import hashlib
import json
import os
import sqlite3
from pathlib import Path
import sys

from isabelle import ROOT, ISOLATED_HOME
from proof_process import run_bounded
from test_exports import snapshot


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fields', action='store_true')
    parser.add_argument('--memory-mib', type=int, default=12288)
    parser.add_argument('--timeout-seconds', type=int, default=1200)
    args = parser.parse_args()
    output = ROOT / 'build/proofs'
    output.mkdir(parents=True, exist_ok=True)
    report = dict(release='Isabelle2025-2', jobs=[], reads=[])
    home = Path(os.environ.get('USER_HOME', Path.home())) / '.isabelle'
    before = snapshot(home)
    # Existing statement exports are an I1 prerequisite. The build must not
    # replace them while recording proofs in separate sessions.
    hol_dbs = list(ISOLATED_HOME.glob('**/log/HOL.db'))
    def digest(path):
        with path.open('rb') as stream:
            return hashlib.file_digest(stream, 'sha256').hexdigest()
    hol_before = {str(p): digest(p) for p in hol_dbs}

    def job(name, *arguments):
        command = [sys.executable, str(ROOT / 'scripts/isabelle.py'), *arguments]
        print(f'Proof gate: {name}', flush=True)
        try:
            result = run_bounded(command, cwd=ROOT, log=output / f'{name}.log',
                                 memory_mib=args.memory_mib,
                                 timeout_seconds=args.timeout_seconds)
        except RuntimeError as ex:
            report['jobs'].append(dict(name=name, **ex.args[1]))
            raise
        report['jobs'].append(dict(name=name, **result))

    def read(name, session, theory, refusal=False):
        path = output / f'{name}.json'
        path.unlink(missing_ok=True)
        values = ', '.join(json.dumps(v) for v in [session, theory, str(path)])
        job(name, 'run', 'scala', '-e',
            f'isabelle.isabelle_bridge.Proof_Reader_Test.main(Array({values}))')
        if not refusal:
            measurement = json.loads(path.read_text())
            database = next(ISOLATED_HOME.glob(f'**/log/{session}.db'))
            with sqlite3.connect(database.as_uri() + '?mode=ro', uri=True) as db:
                count, size = db.execute('SELECT count(*), coalesce(sum(length(body)), 0) '
                                        'FROM isabelle_exports WHERE theory_name = ? '
                                        'AND name LIKE ?', (theory, 'proofs/%')).fetchone()
            measurement.update(proof_export_entries=count, stored_proof_bytes=size)
            report['reads'].append(measurement)

    try:
        job('component', 'build')
        job('fixture-build', 'run', 'build', '-v', '-j', '1', '-o', 'export_theory=true',
            '-d', 'tests/fixtures', 'Bridge_Proof_Test')
        read('fixture-read', 'Bridge_Proof_Test', 'Bridge_Proof_Test.Proof_Fixture')
        read('missing-ancestor', 'Bridge_Proof_Test',
             'Bridge_Proof_Test.Proof_Unrecorded_Ancestor', refusal=True)
        read('statement-only', 'HOL', 'HOL.Fields', refusal=True)
        read('native-oracle', 'Bridge_Proof_Test', 'Bridge_Proof_Test.Proof_Oracle', refusal=True)
        if args.fields:
            job('fields-build', 'run', 'build', '-v', '-j', '1', '-o', 'export_theory=true',
                '-d', 'tests/fixtures', 'Bridge_Proof_Fields')
            read('fields-read', 'Bridge_Proof_Fields', 'HOL.Fields')
        report['passed'] = True
    finally:
        report['developer_home_unchanged'] = snapshot(home) == before
        report['hol_databases'] = hol_before
        report['hol_databases_unchanged'] = all(digest(Path(p)) == sha
                                                for p, sha in hol_before.items())
        (output / 'report.json').write_text(json.dumps(report, indent=2) + '\n')
        if not report['developer_home_unchanged'] or not report['hol_databases_unchanged']:
            raise RuntimeError('Proof gate changed the developer home or HOL statement database')
    print('Native proof recording, reading, refusals and home isolation: passed', flush=True)


if __name__ == '__main__':
    main()
