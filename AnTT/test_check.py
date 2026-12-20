"""The report must include both kernel checks and no omissions."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase, main

if __package__:
    from . import check
else:
    import check


class ReportTests(TestCase):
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


if __name__ == "__main__":
    main()
