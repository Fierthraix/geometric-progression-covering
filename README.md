# Sanna

Exact second covering constant C2 = 1/3, from Sanna (arXiv:1311.4331), and the sharp three-point bound for geometric progressions with no rational positive power of the ratio. Source: https://arxiv.org/abs/1311.4331.

Audited theorem declarations are listed in Audit.lean and Axioms.txt, from the original successful local audit. This is an unchanged dependency-closed selection. The portable Lake wrapper pins Lean 4.36.0 and the original dependencies; the extracted proof modules were rebuilt and their listed axioms rechecked directly with the pinned compiler and existing compiled dependencies; fresh Lake dependency installation is not claimed. Run lake build and lake env lean Audit.lean. See [Proof.md](Proof.md) for the mathematical explanation. Sources credited; AI-assisted; priority and external review are not established.

## First covering constant C1 (follow-up)

[Verified finite approximation theorem](C1/README.md): the ordinary limiting covering rate for the positive integers attains Sanna's infimum over all feasible arithmetic progressions. Explicit computable rational approximants A_Y satisfy |C1 - A_Y| <= 1/(2Y) for every integer Y >= 1. This gives an effective characterization, not an elementary closed form or a tighter decimal enclosure. The precise theorem is First.Source.evaluation in [Statement.lean](C1/Statement.lean). The separate C1 proof directory contains all prerequisite modules, a fresh-build audit of 167 declarations, and reproducible build instructions. The original C2 project remains unchanged.

## Faster C1 approximation and two-prime structure

[Follow-up proof and verification](C1Fast/README.md) (Lean 4.36.0): divisor compression, exact two-prime grid optimization and a closed formula for two-prime moduli, improved uniform error |C1 - A_Y| <= log(4)/(Y log Y) for Y >= 2, and formal enclosure 0.341 < C1 < 0.37. The tighter interval 0.357846698 < C1 < 0.364126672 is verified by two separate exact-arithmetic programs, not Lean. The matching asymptotic error order was analytical in this checkpoint; the subsequent C1Size proof below formalizes it. No elementary closed form for C1 is claimed. Both preceding proofs are preserved.

## Sharp C1 convergence, multiplicative tiles and limiting-rate orderings

[C1Size](C1Size/README.md): the original rational approximants have eventually positive signed error with matching two-sided order 1/(Y log Y), proved in First.signed_rate and First.sharp_source. First.Tiles.variational proves the two equivalent infima over finite multiplicative tiles and divisor sets, with no finite minimizer. First.Tiles.cardinal_theta proves the optimal gap under a tile-cardinality budget n is of order 1/(log n (log log n)^2). The 484-theorem replay and source checksum manifest are included.

[C1Ordering](C1Ordering/README.md): ordinary limiting covering rates, integral-start minimizers, denominator-dependent gap bounds, and the exact criterion for arbitrarily separated affine-denominator deficits on sets of positive lower density. Every strict ordering of a finite block of consecutive rates occurs with positive lower density. The 347-theorem replay includes the preceding spectrum and endpoint results. Leading constants, limiting-distribution refinements and the tighter numerical interval remain outside Lean. Credits, scope and reproducibility instructions are in both directories. The independent earlier proof checkpoints are preserved; each new directory is self-contained and should be built separately using its own verify.sh.
