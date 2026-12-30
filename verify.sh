#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=1
sha256sum -c SHA256SUMS
python3 scripts/upstream.py
python3 scripts/gate0.py

modules=(Pin654 Angle Shapes Alignment)
if grep -nE '\b(sorry|admit|native_decide|axiom|unsafe|implemented_by|extern|ofReduceBool|trustCompiler|opaque|run_cmd|initialize)\b|debug\.(skipKernelTC|byAsSorry)' *.lean; then
    echo "Forbidden Lean source construct" >&2
    exit 1
else
    test "$?" -eq 1
fi
if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]]; then
    lake exe cache get
fi
rm -rf -- .lake/build
lake build "${modules[@]}"
for module in "${modules[@]}"; do
    echo "Kernel replay of $module"
    lake env leanchecker "$module"
done
python3 scripts/audit.py "${modules[@]}"
sha256sum -c --quiet SHA256SUMS
echo "Verification passed"
