"""The resource supervisor must stop descendants, not just the launcher."""
import sys
import tempfile
import time
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'scripts'))
from proof_process import run_bounded


class ProofProcessTest(unittest.TestCase):
    def run_job(self, code, memory=256, timeout=5):
        with tempfile.TemporaryDirectory() as tmp:
            return run_bounded([sys.executable, '-c', code], cwd=tmp,
                               log=Path(tmp) / 'job.log', memory_mib=memory,
                               timeout_seconds=timeout)

    def test_success(self):
        result = self.run_job('import time; time.sleep(0.2)')
        self.assertEqual(result['exit_code'], 0)
        self.assertGreater(result['peak_rss_bytes'], 0)

    def test_memory_descendant(self):
        with tempfile.TemporaryDirectory() as tmp:
            code = ('import subprocess, sys, time; from pathlib import Path; '
                    'child = subprocess.Popen([sys.executable, "-c", '
                    '"import time; a = bytearray(80*1024**2); time.sleep(20)"], '
                    'start_new_session=True); '
                    'Path("child.pid").write_text(str(child.pid)); time.sleep(20)')
            with self.assertRaisesRegex(RuntimeError, 'aggregate RSS') as caught:
                run_bounded([sys.executable, '-c', code], cwd=tmp,
                            log=Path(tmp) / 'job.log', memory_mib=48, timeout_seconds=5)
            self.assertLess(caught.exception.args[1]['seconds'], 5)
            pid = int((Path(tmp) / 'child.pid').read_text())
            for _ in range(20):
                stat = Path(f'/proc/{pid}/stat')
                if not stat.exists() or stat.read_text().rsplit(')', 1)[1].split()[0] == 'Z':
                    break
                time.sleep(0.01)
            else:
                self.fail('detached child survived the memory-limit refusal')

    def test_timeout_and_exit(self):
        with self.assertRaisesRegex(RuntimeError, 'exceeded.*seconds'):
            self.run_job('import time; time.sleep(20)', timeout=0.3)
        with self.assertRaisesRegex(RuntimeError, 'proof job failed'):
            self.run_job('raise SystemExit(7)')
