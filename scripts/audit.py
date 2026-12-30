"""Check dependency pins and audit every public theorem in the four modules."""
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

manifest = json.loads(Path("lake-manifest.json").read_text())
for package in manifest["packages"]:
    path = Path(manifest["packagesDir"]) / package["name"]
    git = ["git", "-C", str(path)]
    rev = subprocess.check_output(git + ["rev-parse", "HEAD"], text=True).strip()
    if rev != package["rev"] or subprocess.check_output(git + ["status", "--porcelain", "-uno"]):
        sys.exit(f"Revision mismatch or local changes in {path}")
print("Dependency pins match", flush=True)

modules = sys.argv[1:]
names = []
for module in modules:
    text = Path(module + ".lean").read_text()
    namespace, = re.findall(r"^namespace ([\w.]+)$", text, re.M)
    names.extend(namespace + "." + t for t in re.findall(r"^theorem (\w+)", text, re.M))
if len(set(names)) != 23:
    sys.exit("Unexpected public theorem inventory")
with tempfile.TemporaryDirectory() as tmp:
    path = Path(tmp) / "Audit.lean"
    path.write_text("".join(f"import {m}\n" for m in modules) +
                    "".join(f"#print axioms {n}\n" for n in names))
    output = subprocess.check_output(["lake", "env", "lean", str(path)], text=True)
print(output, end="")
allowed = {"propext", "Classical.choice", "Quot.sound"}
reports = re.findall(r"'([\w.]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", output)
if [n for n, _ in reports] != names:
    sys.exit("Incomplete axiom audit")
for name, axioms in reports:
    if axioms and not set(re.split(r",\s*", axioms)) <= allowed:
        sys.exit(f"Unexpected dependency of {name}")
