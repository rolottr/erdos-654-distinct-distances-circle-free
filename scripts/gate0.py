"""Replay both packets, including controls, in fresh temporary directories."""
import hashlib
import json
from pathlib import Path
import re
import resource
import shutil
import subprocess
import sys
import tempfile


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def run(script, *args, violation=None):
    p = subprocess.run([sys.executable, script.name, *args], cwd=script.parent,
                       capture_output=True, timeout=10)
    output = (p.stdout + p.stderr).decode()
    if violation:
        require(p.returncode == 10 and output.startswith("VIOLATION: " + violation),
                f"Expected rejection of {violation}, got {p.returncode} {output}")
        print(output.strip())
    else:
        require(p.returncode == 0 and not p.stderr, f"Unexpected verifier output {output}")
        if "--control" in args:
            require(output.endswith("CONTROL_OK\n"), "Missing positive control")
            print(script.name, "CONTROL_OK")
    return p.stdout


def replay(folder, work):
    receipt = json.loads((folder / "gate0_receipt.json").read_text())
    script = work / receipt["script"]
    shutil.copyfile(folder / script.name, script)
    digest = hashlib.sha256(script.read_bytes()).hexdigest()
    require(receipt["status"] == "pass" and receipt["exit_code"] == 0 and
            receipt["script_sha256"] == digest, f"Invalid receipt for {folder}")
    grid = folder.name == "checks"
    args = ["--emit"] if grid else ["--write-constants", "constants.json"]
    output = run(script, *args)
    require(hashlib.sha256(output).hexdigest() == receipt["stdout_sha256"],
            f"Output changed in {folder}")
    print(output.decode(), end="")
    manifest = (work / "constants.json").read_bytes()
    require(manifest == (folder / "constants.json").read_bytes(), "Constants changed")
    data = json.loads(manifest)
    require(data["script_sha256"] == digest and data["script"] == script.name,
            "Wrong constants source")
    constants = data["constants"] if grid else {
        k: v for k, v in data.items() if k not in {"script", "script_sha256"}}
    doc = (folder / ("proof.md" if grid else "report.md")).read_text()
    tags = re.findall(r"<!-- const:(\w+) -->(.*?)<!-- /const -->", doc)
    require(set(constants) == {k for k, v in tags} and
            all(str(constants[k]) == v for k, v in tags), "Documentation mismatch")
    if grid:
        run(script, "--self-test", violation="line cap 2 > 1")
    else:
        for name, reason in [
            ("planted_collinear_B8", "B8_col_no_three_collinear"),
            ("planted_concyclic_rect", "rect_no_four_concyclic"),
            ("planted_circle_mult3_R1", "R1_as_maxC2_circle_multiplicity"),
            ("planted_tightened_T_bound", "B8_tight_T_lower_bound"),
            ("planted_insufficient_onestep_S", "B8_badS_onestep_coverage"),
        ]:
            run(script, "--plant-fault", name, violation=f"{name}: {reason}")
    run(script, "--self-test", "--control")


resource.setrlimit(resource.RLIMIT_AS, (2**31, 2**31))
for directory in ("checks", "compute"):
    with tempfile.TemporaryDirectory() as work:
        replay(Path(directory), Path(work))
print("Gate-0 passed")
