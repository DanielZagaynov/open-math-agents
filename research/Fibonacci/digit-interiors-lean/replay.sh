#!/usr/bin/env bash
set -euo pipefail

proof_dir=$(cd "$(dirname "$0")" && pwd)
checkout=$(cd "$1" && pwd)
registry=$(git -C "${2:-$proof_dir}" rev-parse --show-toplevel)
theorem_commit=2fc7bea12d398fbc8ea758ecb8516efe8e3ef33d
catalogue_commit=f473a3e3e106ac96bbff437ad395ee11206462fe
test "$(git -C "$checkout" rev-parse HEAD)" = "$theorem_commit"
cd "$checkout"
for source in FibCore.lean FibUnitApplication.lean FibonacciDigitDeletion.lean CatalogueCheck.lean; do
  cp "$proof_dir/$source" "$source"
done
mkdir -p OMAStatements .lake/build/lib/lean/OMAStatements
for id in 077371 077373; do
  git -C "$registry" show "$catalogue_commit:statements/oeis-a$id.lean" \
    > "OMAStatements/S_oeis_a$id.lean"
done
sha256sum -c <<'HASHES'
0c19b776c74f0fe99b571fc37c84c13ca2fbfe3aa0adb21655ec4279d0b2960b  OMAStatements/S_oeis_a077371.lean
a9677de1b8a91e48039e8f7cf8bdcff75e3d3d4121b9463763a40d8682eeb542  OMAStatements/S_oeis_a077373.lean
HASHES
lake exe cache get
lake build DiophantineApproximation.UnitEquationSeveral
for mod in FibCore FibUnitApplication FibonacciDigitDeletion OMAStatements/S_oeis_a077371 OMAStatements/S_oeis_a077373; do
  lake env lean "$mod.lean" -o ".lake/build/lib/lean/$mod.olean"
done
lake env lean CatalogueCheck.lean
