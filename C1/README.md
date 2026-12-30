# An exact finite approximation theorem for Sanna's first constant

**30 December 2026 — follow-up formalization**

For real $v,d>0$, write $g_n(v,d)$ for the minimum number of infinite geometric progressions $\{u q^j:j\ge0\}$ with real $u>0$ and $q>1$ covering the points $v+id$ for integers $0\le i<n$. Then
$$
\boxed{\displaystyle
 C_1=\inf_{v,d>0}\liminf_{n\to\infty}\frac{g_n(v,d)}n
 =\lim_{n\to\infty}\frac{g_n(1,1)}n
 =\lim_{Y\to\infty} A_Y,\qquad
 |C_1-A_Y|\le\frac1{2Y}\quad(Y=1,2,\ldots).}
$$

The rational number $A_Y$ below is defined using only bounded integer searches, finite sums and division. This is an effective evaluation of the infimum in [Carlo Sanna's question, p. 2](https://arxiv.org/pdf/1311.4331#page=2), and a limiting constant for the [initial-interval problem on MathOverflow](https://mathoverflow.net/q/173047). **The entire displayed result has a Lean proof.** The ordinary limit for the positive integers attains the infimum. The statement makes no claim of an elementary closed form, uniqueness of minimizers or an eventual pointwise inequality at the endpoint coefficient.

The precise source theorem is **First.Source.evaluation** in [Statement.lean](Statement.lean). There the input is the actual first term and step. The equivalent normalized statement is **First.first_constant** in [Finite.lean](Finite.lean), using $x=v/d$ and $d$. Both include convergence of the rational approximants and the quantitative error. [Corollary.lean](Corollary.lean) also gives the unconditional joint large-length and large-interval limit $C_1$ for real or rational padding in [CANT 2014.2.1, pp. 30–31](https://arxiv.org/pdf/1406.3558v2#page=30). Requiring all extra terms to be integers gives a different joint limit, $1/2$, in [IntegerLimit.lean](IntegerLimit.lean).

**Zero-start boundary.** Sanna permits $v=0$ but requires $u>0$ on [p. 1](https://arxiv.org/pdf/1311.4331#page=1). A set containing zero therefore has no cover. The source formulation explicitly takes all nonnegative starts having finite covers. Lean proves these are precisely the positive starts. Assigning infinite cost when impossible gives the same infimum. For every positive length and feasible start, Lean proves the minimum exists, is positive and is attained. At length zero the auxiliary count is zero, immaterial to the limit.

## Finite formula

Write $[n]=\{1,\ldots,n\}$. For a finite set $S$ of positive integers let $F(S)$ be the cheapest cover charging 2 per geometric progression and 1 per single point. Since two single points can always share a progression, the original minimum is $\lceil F(S)/2\rceil$. Let
$$
M=(Y!)^{2Y},\quad P=M^2,\quad
S_M(r)=\{s\le r: s>0,\ s\mid M\},\qquad
U_M(n)=\sum_{\substack{1\le t\le n\\(t,M)=1}}
 F\big(S_M(\lfloor n/t\rfloor)\big).
$$
Then
$$
A_Y=U_M(P)/(2P).
$$

Here is the bounded search for each cost. For $S\subseteq[M]$ form the sets
$$
B(x,a,b)=\{y\in S:\exists j\in\{0,\ldots,M\},\; yb^j=xa^j\},
\quad 1\le x\le M,\quad 1\le b<a\le M.
$$
Keep distinct sets with at least three points. Minimize $2|\mathcal D|+|S\setminus\bigcup\mathcal D|$ over all subfamilies $\mathcal D$. [Coding.lean](Coding.lean) and [Finite.lean](Finite.lean) prove equality with $F(S)$ and implement the search.

Indeed, for any progression covering at least three points in $S$, take its first hit $x$. If $q$ is the ratio, every subsequent hit occurs at an offset with rational $q^j$. Such offsets are multiples of the least positive one giving a rational power, by division with remainder. Using that power as new ratio $a/b$ in lowest terms, each hit $y=x(a/b)^i$ has $a^i\mid y$. At least one $i$ is positive, giving $a\le M$. Also $i<2^i\le a^i\le M$. This bounds all parameters without assuming rationality of the original geometric progression.

The search grows extremely fast. For $Y=3$, $M=46{,}656$ and $P=2{,}176{,}782{,}336$. The code establishes theoretical computability. The earlier numerical enclosure $0.353953<C_1<0.367358$ used a different, external certificate. This project neither tightens that enclosure nor proves its decimals in Lean. The older definition **ReverseCover.IntervalResult** includes those numerical bounds and is not invoked as a theorem or an assumption.

## Why the interval has a limit

Each represented target has a unique expression $x=ts$ with $s\mid M$ and $(t,M)=1$. Necessarily $s=\gcd(x,M)$. Failure implies $p^{2Y}\mid x$ for a prime $p\le Y$. Indeed a prime common to $M$ and $x/\gcd(x,M)$ is coprime to $M/\gcd(x,M)$, so its full power in $M$ divides $\gcd(x,M)$. There are at most $Yn/2^{2Y}\le n/Y$ missing targets.

Independent covers for each $t$ plus separate missing points give $F([n])\le U_M(n)+n/Y$. For the other direction omit all multiples of $p^2$ with primes $p>Y$, losing at most $n\sum_{j>Y}1/(j(j-1))=n/Y$ targets. On any three retained hits of one progression each such valuation is an affine function of the occupied index, by clearing the gaps between indices. It takes only the values 0 and 1, so it is constant. All represented retained hits in any group of at least three therefore have the same $t$. Smaller groups may be replaced by single points without raising doubled cost. Restoring the omitted represented points singly yields
$$
|F([n])-U_M(n)|\le n/Y.
$$

Put $\Delta_s=F(S_M(s))-F(S_M(s-1))$. Only divisors of $M$ contribute. Interchanging two finite sums gives
$$
U_M(n)=\sum_{s\mid M}\Delta_s\#\{t\le n/s:(t,M)=1\}.
$$
Since $P/s$ is a multiple of $M$, every coprime-count period is complete at $n=P$. Consequently $U_M(kP)=kU_M(P)$ exactly. Monotonicity between successive multiples gives $U_M(n)/n\to U_M(P)/P$. The uniform approximation above makes $F([n])/n$ Cauchy as $Y$ can be arbitrarily large, with limiting error at most $1/Y$ for each model. Restoring the ceiling gives the displayed bound on $A_Y$.

The key formal steps are [Plans.lean](Plans.lean), [Transport.lean](Transport.lean), [Parts.lean](Parts.lean), [Sieve.lean](Sieve.lean), [RoughFibres.lean](RoughFibres.lean), [Fibres.lean](Fibres.lean), [Period.lean](Period.lean) and [Interval.lean](Interval.lean).

## Why the initial interval minimizes the rate

For irrational $v/d$ the previously established [tail argument](IrrationalTail.lean) gives a limiting rate of $1/2$ via [ShiftCover.lean](ShiftCover.lean). A polynomial relation would be necessary for any triple. In the algebraic irrational case evaluation at another conjugate and eventual strict curvature exclude triples entirely in a sufficiently distant tail. The interval rate is at most $1/2$ by pairing.

For rational $v/d=a/b>0$ in lowest terms, scale targets to the set $T_n=\{a+bi:0\le i<n\}$. Here is a direct comparison which does not require evaluating every residue-class limit.

Fix $Y\ge1$ and redefine $M$ for the comparison only by
$$
M=\left(\prod_{\substack{1\le i\le Y\\(i,b)=1}} i\right)^{2Y},\qquad K=(a+1)M^2.
$$
Again use represented $x=ts$ with $s\mid M$ and $(t,M)=1$, losing at most $n/Y$ targets. Keep $x+K\le n$, at a cost of at most $K$ further targets. Choose $0\le j<b$ with $jMs\equiv a\bmod b$, possible since $Ms$ is a unit. Map
$$
t'=bt+(j+ba)M,\qquad f(x)=t's.
$$
We have $(t',M)=1$, $f(x)\equiv a\bmod b$ and $a\le f(x)\le b(x+K)\le bn$, giving $f(x)\in T_n$. The image determines $s$ by gcd and thus determines $t'$. Moreover $t'$ alone determines $j$ by reduction modulo $b$, hence $t$ as well. This proves injectivity.

Discard images divisible by $p^2$ for some prime $p>Y$. This loses at most $bn/Y$ points. Consider any covering progression of $T_n$ meeting at least three remaining images. Their valuations at primes above $Y$ are constant by the same three-point argument as before. At primes through $Y$ the factor $t'$ has valuation zero, since each such prime either divides $M$ or divides $b$ and is excluded by the target residue. All these images thus have the same $t'$, and hence the same original $t$. One rescaling by $t/t'$ recovers their preimages on a single progression. For at most two hits the corresponding individual costs suffice.

This proves the finite inequality
$$
F([n])\le F(T_n)+K+(1+b)n/Y.
$$
Take the lower limit after division by $2n$ at fixed $Y$, then send $Y$ to infinity. This compares the interval limit with every rational shift. The formal proof is in [LiftClass.lean](LiftClass.lean), [Compare.lean](Compare.lean), [Original.lean](Original.lean) and [Attainment.lean](Attainment.lean).

## Scope, checks and provenance

The smooth-number approach has a precedent in [McNew, §§4–5](https://arxiv.org/pdf/1310.2277#page=8) for sets avoiding three-term geometric progressions. The earlier [computational discussion](https://math.stackexchange.com/q/1385991) includes weighted covering ideas, and [Eberhard's answer](https://mathoverflow.net/a/173075) gives interval bounds. The present proof uses a finite divisor model and a direct map from almost all of an interval into a prescribed progression. A targeted search covered the source paper, the earlier discussions, follow-up searches for a solution, and the pinned Lean Pool challenge and overview files. No assertion of priority is made. Two separate AI-assisted mathematical reviews checked the proof and the statement, with particular attention to recovery of each original cofactor, the limiting error, and the domain of $v$. AI-assisted research; no assertion of mathematical priority or independent external acceptance is made.

The original arithmetic snapshot and the public C₂ project are unchanged. This directory includes local copies of the prerequisite proofs for reproducibility. Lean uses only Mathlib and the included modules. All example evaluations are separate from the theorem proofs. In particular, no external computation or solver output is assumed in the proof.

## Reproduce

The clean run used Lean 4.36.0 at 611c117b, [Lean Pool at fe4ae180](https://github.com/LeanPool/lean-pool/tree/fe4ae180880786344abaeff253be34ce33a7915b) and [Mathlib at fc4f59e5](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). Run the following from this directory under Ubuntu with the two environment variables described below set.

    sha256sum -c SHA256SUMS.txt
    bash verify.sh

[lean.sh](lean.sh) requires a prebuilt installation. Supply LEAN_BIN as the absolute path of the matching Lean executable and MATHLIB_LEAN_PATH as a colon-separated list of the compiled Mathlib and transitive dependency directories. The runner needs Bash, standard GNU utilities and Python 3. No installation or package fetching is performed.

[verify.sh](verify.sh) builds sequentially into a new directory with two Lean threads, warnings treated as errors, and 120 seconds per module. [Audit.lean](Audit.lean) and [audit.py](audit.py) check 167 named declarations. [axioms.txt](axioms.txt) records their transitive axiom dependencies. Only propext, Classical.choice and Quot.sound occur. The [clean build log](rebuild.log) records the first full check. [Examples.lean](Examples.lean) prints the main statements and evaluates $A_1=1/2$, $F([8])=6$ and $A_2=3/8$. See [examples.txt](examples.txt).
