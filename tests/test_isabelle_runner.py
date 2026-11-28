"""Release and home isolation checks, without starting Isabelle."""
import importlib.util
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

spec = importlib.util.spec_from_file_location(
    'bridge_isabelle', Path(__file__).resolve().parents[1] / 'scripts/isabelle.py')
runner = importlib.util.module_from_spec(spec)
spec.loader.exec_module(runner)


class IsabelleRunnerTest(unittest.TestCase):
    def test_run_refuses_wrong_release_before_executing_command(self):
        result = subprocess.CompletedProcess([], 0, stdout='Isabelle2025\n')
        with patch.object(runner, 'isabelle', return_value=result) as invoke:
            with patch('sys.argv', ['isabelle.py', 'run', 'build', 'HOL']):
                with self.assertRaisesRegex(SystemExit, 'pins'):
                    runner.main()
        self.assertEqual(invoke.call_args_list, [unittest.mock.call('version', capture=True)])

    def test_run_checks_release_and_preserves_arguments_and_exit_code(self):
        with patch.object(runner, 'isabelle', side_effect=[
            subprocess.CompletedProcess([], 0, stdout='Isabelle2025-2\n'),
            subprocess.CompletedProcess([], 7),
        ]) as invoke, patch('sys.argv', ['isabelle.py', 'run', 'export', '-n', 'HOL']):
            with self.assertRaises(SystemExit) as caught:
                runner.main()
        self.assertEqual(caught.exception.code, 7)
        self.assertEqual(invoke.call_args_list, [
            unittest.mock.call('version', capture=True),
            unittest.mock.call('export', '-n', 'HOL', check=False),
        ])

    def test_child_uses_isolated_home_without_mutating_parent_environment(self):
        with tempfile.TemporaryDirectory() as tmp:
            isolated = Path(tmp) / 'isolated'
            with patch.object(runner, 'ISOLATED_HOME', isolated), \
                 patch.dict(os.environ, {'HOME': '/developer-home',
                                        'USER_HOME': '/developer-home',
                                        'ISABELLE_SETTINGS_PRESENT': 'true'}), \
                 patch('subprocess.run') as invoke:
                runner.isabelle('version', capture=True)
                self.assertEqual(os.environ['HOME'], '/developer-home')
            self.assertTrue(isolated.is_dir())
            self.assertEqual(invoke.call_args.kwargs['env']['HOME'], str(isolated))
            self.assertEqual(invoke.call_args.kwargs['env']['USER_HOME'], str(isolated))
            self.assertNotIn('ISABELLE_SETTINGS_PRESENT', invoke.call_args.kwargs['env'])
            self.assertEqual(invoke.call_args.args[0], ['isabelle', 'version'])


if __name__ == '__main__':
    unittest.main()
