#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p build
export LOCAL_BUILD=$(mktemp -d build/fresh.XXXXXX)
echo "Fresh build $LOCAL_BUILD"
bash lean.sh --version | grep 'version 4.36.0,'
if grep -nE '\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|extern|partial)\b' -- *.lean; then
  exit 1
fi
for f in Conjugates FourPoints PowerLine PowerGaps Intersections CoverNumber Sanna RoughFibres TailCurve IrrationalTail ShiftCover Plans Transport Parts Sieve Fibres Period Interval LiftClass Compare Original Attainment Coding Finite Statement IntegerBlocks IntegerCover IntegerLimit Parametrize RationalBlocks PaddedCover PaddedLimit Corollary; do
  echo "$f.lean"
  bash lean.sh -o "$LOCAL_BUILD/$f.olean" "$f.lean"
done
bash lean.sh Audit.lean > "$LOCAL_BUILD/axioms.txt"
python3 -I -B audit.py "$LOCAL_BUILD/axioms.txt"
bash lean.sh Examples.lean > "$LOCAL_BUILD/examples.txt"
test "$(tail -3 "$LOCAL_BUILD/examples.txt")" = "$(printf '1 / 2\n6\n3 / 8')"
if [[ -e axioms.txt ]]; then cmp axioms.txt "$LOCAL_BUILD/axioms.txt"; fi
if [[ -e examples.txt ]]; then cmp examples.txt "$LOCAL_BUILD/examples.txt"; fi
echo "Axiom and example checks passed."
