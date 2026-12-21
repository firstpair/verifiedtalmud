"""The report must include both kernel checks and no omissions."""
from contextlib import redirect_stderr, redirect_stdout
from io import StringIO
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from threading import Barrier
from unittest import TestCase, main
from unittest.mock import patch

if __package__:
    from . import check
else:
    import check


class ReportTests(TestCase):
    def test_parallel_by_default(self):
        for args, concurrent in (([], True), (["--parallel-kernels"], True),
                                 (["--serial-kernels", "limited memory"], False)):
            errors = StringIO()
            with self.subTest(args=args), patch("sys.argv", ["check.py", "--context", *args]), \
                    patch.object(check.replay, "read", return_value={}), \
                    patch.object(check, "check", return_value={}) as run, \
                    redirect_stdout(StringIO()), redirect_stderr(errors):
                self.assertEqual(check.main(), 0)
                run.assert_called_once_with(check.replay.root / "context/manifest.json", None, None, concurrent)
                self.assertEqual("limited memory" in errors.getvalue(), not concurrent)

    def test_serial_replay_needs_a_reason(self):
        with patch("sys.argv", ["check.py", "--context", "--serial-kernels", "  "]), \
                redirect_stderr(StringIO()), self.assertRaises(SystemExit) as result:
            check.main()
        self.assertEqual(result.exception.code, 2)

    def test_serial_calls_do_not_count_as_a_parallel_run(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "sample.oantt").write_bytes(b"decl")
            with patch.object(check.time, "monotonic_ns", return_value=1), \
                    self.assertRaisesRegex(ValueError, "did not overlap"):
                check.check_kernels(lambda cmd: self.single(cmd[2]), root, [], 24, True)

    def test_receipts(self):
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "proof.json"
            path.write_text(json.dumps({
                "targets": ["A"], "verdict": "PASSED: 2 of 2 declarations; each kernel checked 5 items"}))
            row = json.dumps(check.expected(path, None))
            check.compare([path], [row], None)
            for data in [[], [row, row], [row.replace("passed", "failed")], [row.replace("5", "0")]]:
                with self.assertRaises(ValueError):
                    check.compare([path], data, None)

    def test_reports(self):
        clean = ("3 modules checked; not checked: 0 files with statements alone, "
                 "0 second files with the same items; not read: 0 other members\n")
        report = "kernel: new\n" + clean + "kernel: proved\n" + clean + "checked: 24 items\npassed\n"
        check.accepted(report, 24)
        for damaged in [report.replace("proved", "new"), report.replace("24", "23"),
                        report.replace("0 files", "2 files", 1), report.replace("0 second", "1 second"),
                        report.removesuffix("passed\n"), report + "failed\n", report + report]:
            with self.assertRaises(ValueError):
                check.accepted(damaged, 24)

    def test_parallel_kernels_share_read_only_input(self):
        barrier = Barrier(2, timeout=5)
        seen = []
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            subdir = root / "lib"
            subdir.mkdir()
            proof = subdir / "sample.oantt"
            proof.write_bytes(b"decl")
            common = ["-j", "1", "--memory-limit", "4GiB", "--step-limit", "500000000"]

            def run(cmd):
                self.assertEqual(cmd[:2], ["antt-core", "--kernel"])
                self.assertEqual(cmd[3:3 + len(common)], common)
                self.assertEqual(Path(cmd[-1]), root)
                for path in (root, subdir, proof):
                    self.assertEqual(path.stat().st_mode & 0o222, 0)
                self.assertEqual(proof.read_bytes(), b"decl")
                seen.append(cmd[2])
                barrier.wait()  # Neither call can finish until the other has started.
                return self.single(cmd[2])

            check.check_kernels(run, root, common, 24, True)
            self.assertEqual(sorted(seen), ["new", "proved"])
            for path in (root, subdir, proof):
                self.assertTrue(path.stat().st_mode & 0o200)

    @staticmethod
    def single(kernel):
        return (f"kernel: {kernel}\n3 modules checked; not checked: 0 files with statements alone, "
                "0 second files with the same items; not read: 0 other members\nchecked: 24 items\npassed\n")

    def test_either_kernel_can_veto_the_batch(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "sample.oantt").write_bytes(b"decl")
            for bad, other in [("new", "proved"), ("proved", "new")]:
                good = self.single(bad)
                for damaged in (self.single(other), good.replace("24", "23"), good.replace("0 files", "1 file"),
                                good.replace("0 second", "1 second"), good + good,
                                good.replace("passed", "failed"), good.replace("passed", "not passed")):
                    def run(cmd):
                        return damaged if cmd[2] == bad else self.single(other)
                    with self.subTest(kernel=bad, damaged=damaged), self.assertRaises(ValueError):
                        check.check_kernels(run, root, [], 24, True)

                def failed(cmd):
                    if cmd[2] == bad:
                        raise ValueError("nonzero exit")
                    return self.single(other)
                with self.assertRaisesRegex(ValueError, "nonzero exit"):
                    check.check_kernels(failed, root, [], 24, True)

    def test_empty_or_changed_cache(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            with self.assertRaisesRegex(ValueError, "Empty"):
                with check.shared_cache(root):
                    self.fail("No files to check")
            proof = root / "sample.oantt"
            proof.write_bytes(b"decl")
            with self.assertRaisesRegex(ValueError, "changed"):
                with check.shared_cache(root):
                    proof.chmod(0o600)
                    proof.write_bytes(b"edit")


if __name__ == "__main__":
    main()
