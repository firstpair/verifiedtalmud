"""Exercise the real Lake graph on a disposable miniature library."""
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import shutil
import subprocess
import sys

root = Path(__file__).resolve().parents[1]


def run(work):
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

    # Two independent consumers may share only the imported Catalog.
    write("Shared", "def value : Nat := 2")
    write("Catalog", "def catalogValue : Nat := 1")
    write("Left", "import VerifiedTalmud.Catalog\ntheorem atOne : catalogValue = 1 := rfl")
    write("Right", "import VerifiedTalmud.Catalog\ntheorem positive : 0 < catalogValue := by decide")
    with (work / "VerifiedTalmud.lean").open("a") as out:
        out.write("import VerifiedTalmud.Left\nimport VerifiedTalmud.Right\n")
    check(3)
    log = work / ".lake/build/replay.log"
    assert "shared Catalog imports for 2 modules" in log.read_text()
    check(0)
    # Replace just the imported artifact. The old proof of equality must now fail
    # in the kernel, even with a valid sibling in the same batch.
    write("Catalog", "def catalogValue : Nat := 2")
    subprocess.run(["lake", "build", "VerifiedTalmud.Catalog"], cwd=work,
                   check=True, stdout=subprocess.DEVNULL)
    selected = work / "stale"
    selected.write_text("VerifiedTalmud.Right\nVerifiedTalmud.Left\n")
    stale = subprocess.run(["lake", "env", "lean", str(root/"scripts/ReplaySelected.lean")],
                           env={**os.environ, "VERIFIED_REPLAY_NAMES": str(selected)},
                           cwd=work, text=True, capture_output=True)
    result = stale.stdout + stale.stderr
    assert stale.returncode != 0 and "VerifiedTalmud.Left:" in result and "atOne" in result, result
    print("The shared import check rejected a stale equality proof.")


# This integration check runs Lake. Keep importing the Python tests side-effect free.
if __name__ == "__main__":
    with TemporaryDirectory() as temp:
        run(Path(temp))
