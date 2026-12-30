#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. See LICENSE.
# version 1.00 - Build the proof and record the dependencies of the declarations in the claim map.
set -euo pipefail
cd "$(dirname "$0")/.."
if [[ ${1:-} == --test ]]; then
    exec python3 -B scripts/audit.py --test
fi
if [[ $# -ne 0 ]]; then echo "usage: scripts/check.sh [--test]" >&2; exit 2; fi
(cd .. && sha256sum --check lean/FROZEN_STATEMENTS_SHA256SUMS)
python3 -B scripts/audit.py --scan
if [[ ! -s .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]]; then
    if [[ -L .lake/packages || -L .lake/packages/mathlib ]]; then
        echo "The linked library lacks Mathlib.olean." >&2
        exit 1
    fi
    lake exe cache get
fi
lake --no-cache build RegistrySolution PrintAxioms
python3 -B scripts/audit.py
echo "PASS Build, source scan and claim audit."
