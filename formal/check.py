"""Build the two Lean projects and verify each listed declaration."""

import re
import subprocess
from pathlib import Path

ALLOWED = {"propext", "Quot.sound", "Classical.choice"}


def check(path, count):
    source = (path / "Verify.lean").read_text()
    expected = re.findall(r"^#print axioms (\S+)$", source, re.MULTILINE)
    if len(expected) != len(set(expected)) or len(expected) != count:
        raise ValueError("Declaration count changed")
    subprocess.run(["lake", "build"], cwd=path, check=True)
    logs = subprocess.check_output(
        ["lake", "env", "lean", "Verify.lean"], cwd=path, text=True
    )
    print(logs, end="")
    found = []
    for s in logs.splitlines():
        m = re.fullmatch(
            r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])",
            s,
        )
        if not m or (m[2] and not set(m[2].split(", ")) <= ALLOWED):
            raise ValueError(s)
        found.append(m[1])
    if found != expected:
        raise ValueError("Incomplete declaration check")
    print(f"Verified {len(found)} declarations")


if __name__ == "__main__":
    root = Path(__file__).resolve().parent
    check(root, 44)
    check(root / "Reach", 36)
