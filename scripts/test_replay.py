"""Exercise the real Lake graph on a disposable miniature library."""
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil
import subprocess
import sys

root = Path(__file__).resolve().parents[1]
with TemporaryDirectory() as temp:
    work = Path(temp)
    for name in ["lakefile.toml", "lean-toolchain", "lake-manifest.json"]:
        shutil.copy(root / name, work / name)
    lib = work / "VerifiedTalmud"
    lib.mkdir()
    def write(name, source):
        (lib / (name + ".lean")).write_text(source + "\n")
    write("Shared", "def value : Nat := 1")
    write("FromShared", "import VerifiedTalmud.Shared\ndef copy := value")
    write("Further", "import VerifiedTalmud.FromShared\ntheorem lower : 1 ≤ copy := by decide")
    write("Unrelated", "theorem independent : True := trivial")
    (work / "VerifiedTalmud.lean").write_text(
        "import VerifiedTalmud.Further\nimport VerifiedTalmud.Unrelated\n")
    def check(n):
        subprocess.run(["lake", "build"], cwd=work, check=True, stdout=subprocess.DEVNULL)
        r = subprocess.run([sys.executable, root/"scripts/replay.py"], cwd=work, text=True,
                           stderr=subprocess.PIPE)
        print(r.stderr, end="")
        assert r.returncode == 0 and f"{n} modules need replay," in r.stderr
    check(4)
    check(0)
    write("Shared", "def value : Nat := 2")
    check(3)
    assert set((work / ".lake/build/replay.log").read_text().splitlines()) == {
        "replaying VerifiedTalmud." + m for m in ["Shared","FromShared","Further"]}
    check(0)
    write("Further", "import VerifiedTalmud.FromShared\ntheorem lower : 2 ≤ copy := by decide")
    check(1)
    write("Shared", "def value : Nat := 1")
    failed = subprocess.run(["lake", "build"], cwd=work, capture_output=True)
    assert failed.returncode and b"Further.lean" in failed.stdout + failed.stderr
    print("A broken dependent proof failed the build as expected.")
