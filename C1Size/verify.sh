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
for f in Conjugates FourPoints PowerLine PowerGaps Intersections CoverNumber Sanna RoughFibres TailCurve IrrationalTail ShiftCover Plans Transport Parts Sieve Fibres Period Interval LiftClass Compare Original Attainment Coding Finite Statement Compression RowBound Grid Widths Diagonals Closed Cap Sift ProductLower OddCover Packets Enclosure ChebTail Rate Positive Refined Evaluator SafeStrips TripleGain Combine Signed Band Sharp ShellRigidity ShellCount ShellLoss Charge Mass LogGain Dimension Sparse Branch Weighted ShellEval Box Layers Slices Savings TwoCosts Scalars Compact Multiplicative TileMass TilePrice Packing Domination TileLimit SmoothBest TileProduct SuppMass PairCost PairStep Omitted SupportScales SupportBest Atoms FirstGap AtomCube Harmonic Blocks Ledger Mark Benefits Collect SizeLower Cut CutPrice CutSize BitBound Cardinal; do
  echo "$f.lean"
  bash lean.sh -o "$LOCAL_BUILD/$f.olean" "$f.lean"
done
bash lean.sh Audit.lean > "$LOCAL_BUILD/axioms.txt"
python3 -I -B audit.py "$LOCAL_BUILD/axioms.txt"
if [[ -e axioms.txt ]]; then cmp axioms.txt "$LOCAL_BUILD/axioms.txt"; fi
bash lean.sh Examples.lean > "$LOCAL_BUILD/examples.txt"
cmp examples.txt "$LOCAL_BUILD/examples.txt"
echo "Axiom and example checks passed."
