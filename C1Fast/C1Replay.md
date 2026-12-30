# C1Fast archive verification, 30 December 2026

The extracted original local archive C1Fast.zip passed two checks of its internal manifest and a clean Lean 4.36.0 build. The axiom audit, printed examples and numerical verifier output matched the originals byte for byte. The previous C1Local snapshot also passed its original manifest. No shared toolchain, public repository or archive was edited.

A separate [Python cross-check](C1CrossCheck.py) reads the ZIP without importing any of the research code. It rebuilds GP constraints using primitive rational ratios, computes lifted cost functions one prime at a time, and sums signed correction jumps. It reproduced both outward endpoints on all 4,733 records. The published version of the checker accepts this extracted directory directly. Run:

    python3 -I -B C1CrossCheck.py

The [proof-status report](README.md) distinguishes the Lean theorems, exact computer verification and analytical claims. Combining the latter two would bound the lower limiting coefficient of the factorial approximation error strictly above 0.100070047. This numerical corollary is outside Lean.

## SHA-256 of original input archive and checker (historical, before portable wrapper adaptation)

    c9b09eca71d78457cca6900e568790bafa84b068d98eb0b2ba13e1abf9aec0a6  C1Fast.zip
    e4ffc34ab5fbc3099036ebe1cb5f4e7105850f80a171bb367c14081a31d574c4  C1CrossCheck.py

## Extracted archive replay

```text
Fresh build build/fresh.p4LcRG
Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)
Conjugates.lean
FourPoints.lean
PowerLine.lean
PowerGaps.lean
Intersections.lean
CoverNumber.lean
Sanna.lean
RoughFibres.lean
TailCurve.lean
IrrationalTail.lean
ShiftCover.lean
Plans.lean
Transport.lean
Parts.lean
Sieve.lean
Fibres.lean
Period.lean
Interval.lean
LiftClass.lean
Compare.lean
Original.lean
Attainment.lean
Coding.lean
Finite.lean
Statement.lean
Compression.lean
RowBound.lean
Grid.lean
Widths.lean
Diagonals.lean
Closed.lean
Cap.lean
Sift.lean
ProductLower.lean
OddCover.lean
Packets.lean
Enclosure.lean
ChebTail.lean
Rate.lean
Positive.lean
Refined.lean
Evaluator.lean
221 theorems audited. Axioms used: Classical.choice, Quot.sound, propext
Axiom and example checks passed.
Extracted release replay passed.
```

