"""I1.3 integration: native audits, declaration plans, HOL and pinned AFP exclusions."""
import json
import os
from pathlib import Path
import subprocess
import sys
import time

from afp import fetch, PINNED_AFP
from isabelle import ROOT
from test_exports import run, snapshot


def audit(session, dirs):
    output = ROOT / f'build/audit-{session}.yxml'
    output.parent.mkdir(parents=True, exist_ok=True)
    temporary = output.with_suffix('.tmp')
    temporary.unlink(missing_ok=True)
    start = time.monotonic()
    expression = ('Context.put_generic_context (SOME (Context.Theory (Thy_Info.get_theory "Main"))); '
                  'ML_Context.eval_file ML_Compiler.flags (Path.explode "src/derivation_audit.ML")')
    command = [sys.executable, str(ROOT / 'scripts/isabelle.py'), 'run', 'ML_process',
               '-l', session, '-o', 'threads=4']
    for directory in dirs:
        command += ['-d', str(directory)]
    subprocess.run(command + ['-e', expression], cwd=ROOT, check=True,
                   env=dict(os.environ, BRIDGE_AUDIT_OUTPUT=str(temporary),
                            BRIDGE_AUDIT_VERIFY='1'))
    temporary.replace(output)
    return time.monotonic() - start


def main():
    developer_home = Path(os.environ.get('USER_HOME', Path.home())) / '.isabelle'
    before = snapshot(developer_home)
    try:
        afp = fetch()
        run('build')
        for session, dirs in [('Bridge_Definition_Test', [ROOT / 'tests/fixtures']),
                              ('AnselmGod', [afp])]:
            # Keep heaps for the read-only audit. Reuse the existing HOL export build.
            command = ['run', 'build', '-b', '-o', 'threads=4', '-o', 'export_theory',
                       '-o', 'document=false']
            for directory in dirs:
                command += ['-d', str(directory)]
            run(*command, session)
        for session in ['Bridge_Definition_Test', 'HOL', 'AnselmGod']:
            seconds = audit(session, [ROOT / 'tests/fixtures', afp])
            run('run', 'scala', '-e',
                f'isabelle.isabelle_bridge.Definition_Test.main(Array("{session}"))')
            output = ROOT / f'build/definitions-{session}.json'
            report = json.loads(output.read_text())
            report['audit_process_seconds'] = seconds
            report['audit_bytes'] = (ROOT / f'build/audit-{session}.yxml').stat().st_size
            if session == 'AnselmGod':
                report['afp_release'] = 'AFP-2025-2'
                report['afp_revision'] = PINNED_AFP
            output.write_text(json.dumps(report, indent=2) + '\n')
    finally:
        if snapshot(developer_home) != before:
            raise RuntimeError(f'Developer Isabelle home changed: {developer_home}')
    print('Definitions, exclusions, pinned AFP and home isolation: passed', flush=True)


if __name__ == '__main__':
    main()
