"""Linux development runner for memory-bounded Isabelle proof jobs.

The bound is sampled aggregate RSS of the process tree, including Java and
Poly/ML. It is conservative about shared pages, not an OS allocation limit.
"""
import os
from pathlib import Path
import signal
import subprocess
import time


def process_tree(root, known):
    rows = {}
    for entry in Path('/proc').iterdir():
        if not entry.name.isdecimal():
            continue
        try:
            # comm is parenthesized and can contain spaces or parentheses.
            fields = (entry / 'stat').read_text().rsplit(')', 1)[1].split()
            rows[int(entry.name)] = (int(fields[1]), int(fields[19]),
                                     max(0, int(fields[21])))  # ppid, starttime, rss
        except (FileNotFoundError, ProcessLookupError, PermissionError):
            pass
    owned = {pid for pid, (_, start, _) in rows.items()
             if known.get(pid) == start}
    if root in rows and (root not in known or rows[root][1] == known[root]):
        owned.add(root)
    while True:
        children = {pid for pid, (parent, _, _) in rows.items() if parent in owned} - owned
        if not children:
            break
        owned.update(children)
    known.update({pid: rows[pid][1] for pid in owned})
    return owned, sum(rows[pid][2] for pid in owned) * os.sysconf('SC_PAGE_SIZE')


def run_bounded(command, *, cwd, log, memory_mib, timeout_seconds):
    if memory_mib <= 0 or timeout_seconds <= 0:
        raise ValueError('Proof memory and time limits must be positive')
    start = time.monotonic()
    peak = 0
    problem = None
    known = {}
    log = Path(log)
    log.parent.mkdir(parents=True, exist_ok=True)
    with log.open('w') as output:
        process = subprocess.Popen(command, cwd=cwd, stdout=output,
                                   stderr=subprocess.STDOUT, start_new_session=True)
        try:
            while True:
                _, rss = process_tree(process.pid, known)
                peak = max(peak, rss)
                elapsed = time.monotonic() - start
                if peak > memory_mib * 1024 ** 2:
                    problem = f'proof job exceeded {memory_mib} MiB aggregate RSS'
                elif elapsed > timeout_seconds:
                    problem = f'proof job exceeded {timeout_seconds} seconds'
                if problem or process.poll() is not None:
                    break
                time.sleep(0.1)
        finally:
            # Isabelle gives Poly/ML its own session/process group. Track the
            # descendants too, including reparented children; validate start
            # times so a recycled PID is never treated as part of this job.
            owned, _ = process_tree(process.pid, known)
            for pid in sorted(owned - {process.pid}, reverse=True):
                try:
                    os.kill(pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
            try:
                os.killpg(process.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            process.wait()
    result = dict(command=command, seconds=time.monotonic() - start,
                  peak_rss_bytes=peak, memory_limit_mib=memory_mib,
                  timeout_seconds=timeout_seconds, exit_code=process.returncode,
                  log=str(log))
    if problem or process.returncode:
        raise RuntimeError(f'{problem or "proof job failed"}; see {log}', result)
    return result
