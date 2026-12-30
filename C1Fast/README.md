# Sanna's first covering constant

**30 December 2026 — AI-assisted follow-up formalization**

The main new results are a logarithmic improvement to the approximation error, a closed formula for every two-prime modulus, and a tighter numerical enclosure. The calculations distinguish three levels of verification.

| Status | Result |
|---|---|
| Lean kernel | $0.341<C_1\le978981/2646000<0.37$. For every integer $Y\ge2$, $\lvert C_1-A_Y\rvert\le\log(4)/(Y\log Y)$ and $C_1-A_Y\le Y/(2\cdot4^Y)$. |
| Lean kernel | Divisor compression, validity of interval estimates, exact row optimization for arbitrary left-justified two-prime grids, closed formula for two-prime divisor prefixes and rational evaluations through $Y=4$. |
| Separate exact computation | **$0.357846698<C_1<0.364126672$** from 4,733 local certificates and exact rational integration. This narrows the earlier interval $(0.353953,0.367358)$ by 53.15% in width. See [Certificates.md](Certificates.md). |
| Analytical proof, independently AI-reviewed | $A_Y-C_1=\Theta(1/(Y\log Y))$ with eventual positive sign and explicit bounds on the limiting coefficients. See [SharpRate.md](SharpRate.md). |

The last two rows have no Lean proof in this release. The exact numerical value of $C_1$, an elementary closed form for it, and the existence of a single leading error coefficient remain unresolved here.

## Problem and prior scope

[Carlo Sanna, question on p. 2](https://arxiv.org/pdf/1311.4331#page=2) asks about the infimum of the lower limiting fraction of progressions needed to cover the first $n$ terms of a real arithmetic progression. Use real starts $v\ge0$, steps $d>0$, and covering progressions $\{u q^j:j\ge0\}$ with $u>0$ and $q>1$. A zero arithmetic start has no cover under these conventions. [Statement.lean](Statement.lean) proves that feasibility is equivalent to $v>0$ and formalizes the infimum over all feasible starts and steps. Assigning infinite cost to the infeasible start gives the same infimum.

The [pinned public snapshot](https://github.com/Fierthraix/geometric-progression-covering/tree/3f17986ea561ac0eb71532c37b06f6f0144a2743/C1) proves that the infimum is attained by the ordinary interval limit, and gives the rational sequence $A_Y$ with error at most $1/(2Y)$. Those statements and proofs are prerequisites. This continuation keeps them unchanged. Fourteen core files from Plans through Statement were compared byte for byte with the pinned raw sources. For the public snapshot's first-constant definition and theorem use [Statement.lean](Statement.lean), [Finite.lean](Finite.lean) and [Attainment.lean](Attainment.lean).

Related sources checked include [McNew on GP-free sets, §§4–5](https://arxiv.org/pdf/1310.2277#page=8), the [initial interval question](https://mathoverflow.net/q/173047), [Eberhard's answer](https://mathoverflow.net/a/173075) and [the earlier computational discussion](https://math.stackexchange.com/q/1385991). The earlier arithmetic lane also checked the pinned Lean Pool inventory. The targeted search found no directly matching sharper result. It cannot establish priority. This follow-up is published here; external acceptance is not claimed.

## What the new Lean results say

For positive integer targets $S$, let $F(S)$ denote the least doubled cost, charging 2 per geometric progression and 1 per singleton. The ordinary minimum number of progressions equals $\lceil F(S)/2\rceil$ by pairing individual points. For $M=(Y!)^{2Y}$ define
$$
F_M(t)=F(\{s:s\mid M,\ 1\le s\le t\}),\qquad
\Delta_s=F_M(s)-F_M(s-1).
$$

[Compression.lean](Compression.lean) gives
$$
A_Y=\frac{\varphi(M)}{2M}\sum_{s\mid M}\frac{\Delta_s}{s}.
$$
The argument counts complete coprime periods at every jump. With sorted divisors $d_1<\cdots<d_k$ and $F_i=F_M(d_i)$, the sum is $F_k/d_k+\sum_{i<k}F_i(1/d_i-1/d_{i+1})$. [Positive.lean](Positive.lean) proves the corresponding comparison principle directly by summation by parts. Any pointwise interval bounds with zero empty cost may be used, even when the bounds are nonmonotone.

[Evaluator.lean](Evaluator.lean) supplies three executable functions with correctness theorems. The universal compressedEval visits divisor sites and calls the exhaustive local solver at each site and its predecessor. Repeated costs can be cached by an external implementation. This still has exponential local complexity. The specialized gridEval uses the polynomial row computation at each site. The direct twoPrimeEval needs only the exponent minimum and rational arithmetic. At $Y=3$ there are 49 divisor sites in place of the original $M^2=2,176,782,336$ candidate cofactor indices. Only 14 sites have nonzero jumps. The examples reproduce $A_2=3/8$, $A_3=1093/2916$ and $A_4=9841/26244$. These equalities also have theorem proofs independent of example execution.

**Grid theorem.** For $p>1$, prime $q\nmid p$, a finite set of row indices $I$ and arbitrary lengths $L_j$, the cost of $\{p^i q^j:j\in I,\ 0\le i<L_j\}$ is
$$
\min_{0\le k\le |I|}\biggl(2k+\sum_{j\in I}\min(2,(L_j-k)_+)\biggr).
$$
Clearing progression indices proves that two equal $q$-valuations on distinct hits force every hit to have that valuation. Each other line therefore covers at most one point per row. A cover using $k$ such lines has cost at least the expression above. The first $k$ columns followed by optimal individual rows attain the bound. The all-row cover makes $k>|I|$ unnecessary. See [RowBound.lean](RowBound.lean) and [Grid.lean](Grid.lean).

For primes $p<q$, $A,B\ge1$ and $m=\min(A,B)$, [Widths.lean](Widths.lean), [Diagonals.lean](Diagonals.lean) and [Closed.lean](Closed.lean) specialize this to
$$
F_{p^Aq^B}(t)=\sum_{j=0}^m \bigl([q^j\le t]+[pq^j\le t]\bigr),\qquad
\operatorname{divisorValue}(p^Aq^B)=\frac{(1-p^{-2})(1-q^{-m-1})}{2}.
$$
The proof accounts separately for the last column at $k=A$. The argument does not extend directly to three primes. For example, among the ten integers supported on $5,7,11$ through 121, the triples $(1,5,25)$ and $(49,77,121)$ permit cost 8. Coordinate lines alone yield at best 9 since every coordinate line of at least three hits contains 1. This example is an analytical observation.

**Error.** [Cap.lean](Cap.lean) bounds the loss from omitted small-prime exponents. [Sift.lean](Sift.lean) proves an exact dilation identity after excluding squares from a finite prime band. [ProductLower.lean](ProductLower.lean) and [Refined.lean](Refined.lean) give, for $1\le Y\le Z$ and $Z>1$,
$$
C_1\ge A_Y\prod_{Y<p\le Z}(1-p^{-2})\left(1-\frac{2\log4}{Z\log Z}\right).
$$
[ChebTail.lean](ChebTail.lean) sums the Mathlib bound $\theta(x)\le x\log 4$ by parts. [Rate.lean](Rate.lean) uses it to give the uniform absolute error above, which improves $1/(2Y)$ for $Y>16$. The finite product bound at $Y=3$, $Z=256$ gives the formal lower endpoint.

**Upper construction.** [OddCover.lean](OddCover.lean), [Packets.lean](Packets.lean) and [Enclosure.lean](Enclosure.lean) use doubling chains and three disjoint families of triples. On $N=1323000k$, start with cost $3N/4$. Use $(9,15,25)t$ for odd $N/36<t\le N/25$, $(25,35,49)t$ for $N/100<t\le N/49$ coprime to 30, and $(49,63,81)t$ for $N/175<t\le N/100$ coprime to 30. They save $8085k$, $3672k$ and $1512k$ units respectively. The established full interval limit allows this subsequence. The theorem First.source_enclosure concerns the original infimum directly.

## Reproduction and audit

The pinned environment uses Lean 4.36.0 at 611c117b, [Lean Pool at fe4ae180](https://github.com/LeanPool/lean-pool/tree/fe4ae180880786344abaeff253be34ce33a7915b) and [Mathlib at fc4f59e5](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). From this folder under Ubuntu, with the following environment variables set, run

    sha256sum -c SHA256SUMS.txt
    bash verify.sh
    python3 -I -B check.py
    python3 -I -B C1CrossCheck.py

[lean.sh](lean.sh) requires a prebuilt installation. Supply LEAN_BIN as the absolute path to the matching Lean executable and MATHLIB_LEAN_PATH as the colon-separated compiled Mathlib and transitive dependency paths. The scripts install nothing and build locally into a fresh directory, sequentially, at two Lean threads and 120 seconds per module.

[verify.sh](verify.sh) treats warnings as errors. [Audit.lean](Audit.lean) and [audit.py](audit.py) check 221 named declarations. Only propext, Classical.choice and Quot.sound occur in [axioms.txt](axioms.txt). The [build log](rebuild.log), [executable examples](Examples.lean) and [example output](examples.txt) are included. The kernel proofs use no external numerical certificates. The [separate numerical checker](check.py) needs ordinary Python 3.11 or later and no solver. Its [log](numerical.log) shows every layer. Optional search details are in [Certificates.md](Certificates.md).

Separate AI-assisted analytical checks covered the two-prime row reduction, the sharp-order argument, the aggregate prime-pair saving and the nested bound calculation. The formal prefix and source statements were checked against the pinned definitions. No claim is made that these checks amount to external peer review.

