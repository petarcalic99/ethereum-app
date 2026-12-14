#!/bin/sh
# Regenerate the Lean translation of policy-core and check the proofs.
#   AENEAS_DIR  folder with the charon and aeneas binaries and backends/lean
#               (default: ../../../tools/aeneas, as in lakefile.toml)
# Fails if the proofs break, use sorry, or rely on axioms beyond Lean's standard three.
set -eu
cd "$(dirname "$0")"
AENEAS_DIR="$(cd "${AENEAS_DIR:-../../../tools/aeneas}" && pwd)"

(cd .. && "$AENEAS_DIR/charon" cargo --preset=aeneas --dest-file lean/policy_core.llbc)
"$AENEAS_DIR/aeneas" -backend lean -split-files -dest PolicyCore policy_core.llbc

lake build

if grep -n 'sorry' Proofs.lean; then echo "proofs use sorry" >&2; exit 1; fi
theorems=$(sed -n 's/^theorem \([A-Za-z_]*\).*/\1/p' Proofs.lean)
check=$(mktemp -t axioms).lean
echo 'import Proofs' > "$check"
for t in $theorems; do echo "#print axioms policy_core.proofs.$t" >> "$check"; done
out=$(lake env lean "$check")
echo "$out"
if echo "$out" | grep -v "\[propext, Classical.choice, Quot.sound\]" | grep -q .; then
  echo "unexpected axioms" >&2; exit 1
fi
