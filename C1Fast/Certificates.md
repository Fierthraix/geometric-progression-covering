# Independent numerical enclosure

The certificate check is external to Lean. The argument uses the attainment theorem and the same valuation rigidity proved in the included Lean sources. The nested integral calculation, the verification program and the numerical result below are separate from the kernel proofs.

## From local costs to the constant

For a prime cutoff $Y\ge 3$ let $S_Y(t)$ consist of positive integers at most $t$ supported on primes through $Y$. Let $P_Y=\prod_{p\le Y}(1-1/p)$ and $F$ be the doubled cost, with singletons costing 1 and real geometric progressions of positive start and ratio greater than 1 costing 2. Write
$$ B_Y=\frac{P_Y}{2}\int_1^\infty F(S_Y(t))\,\frac{dt}{t^2}. $$
The integral is finite since $\sum_{s\ Y\text{-smooth}}1/s=1/P_Y$. The uncapped model has $C_1\le B_Y$ and $B_Y\to C_1$ by the first section of [SharpRate.md](SharpRate.md).

For $Q<Y$, each target has a unique factorization $rs$, where $r$ uses only primes in $(Q,Y]$ and $s$ is $Q$-smooth. Covering each fibre separately gives the upper inequality below. Retaining only squarefree $r$ gives the lower one.
$$
\sum_{r\ {\rm squarefree}} F(S_Q(t/r))
\ \le F(S_Y(t))\ \le
\sum_r F(S_Q(t/r)).
$$
Both sums range over the specified new primes only and include $r=1$. To verify the lower inequality, take any GP meeting three retained points. At each new prime the three valuations lie in $\{0,1\}$. Clearing differences of progression indices gives the middle valuation as a strictly convex combination of the outer two. Hence all three values coincide. The same argument for every triple puts all retained hits in one fibre. Any GP hitting at most two retained points can be replaced there by singletons at no extra cost. Thus a global plan yields individual plans on all retained fibres. Scaling by a positive number preserves cost.

Given lower and upper functions for $Q$, lift them by these two sums. Their normalized integrals are the old lower integral multiplied by $\prod_{Q<p\le Y}(1-p^{-2})$ and the old upper integral unchanged. This follows by substituting $t=rx$, using zero for $x<1$, and summing the geometric series in reciprocal scales. In particular, for every $Y$,
$$B_Y\prod_{p>Y}(1-p^{-2})\le C_1\le B_Y$$
by taking the larger cutoff to infinity. This step is independent of the asymptotic prime number theorem.

At cutoff 3, [Diagonals.lean](Diagonals.lean) shows by taking both caps sufficiently large that $F(S_3(t))$ counts precisely the integers $3^j,2\cdot3^j\le t$. These are the 3-smooth members not divisible by 4. The normalized reciprocal sum is $3/8$. This exact function initializes both integrals.

## Finite corrections and infinite tails

At each layer, independently verify lower and upper costs on selected prefixes. Combine them pointwise with the lifted functions using maximum for the lower and minimum for the upper. Propagate information in both directions using $0\le F_{i+1}-F_i\le1$ when one point is added. The upper increment follows by adding a singleton and the lower by restricting a cover. A propagated correction is used only on intervals $[s_i,s_{i+1})$ of consecutive smooth numbers through four times the search cutoff. On the entire remaining tail use the lifted functions unchanged. The exact correction to the normalized integral on one interval is
$$\frac{P_Y}{2}\left(\frac1{s_i}-\frac1{s_{i+1}}\right)(\text{corrected value}-\text{lifted value}).$$
This handles the full infinite tail without numerical quadrature or guesses. A jump of a bound at the end of the corrected range is harmless.

The verifier uses the exact product through 4000 and replaces subsequent primes by all integers bigger than 4000. The latter product telescopes to $4000/4001$ and strictly decreases the positive lower bound. All numerical comparisons and the output rounding use integers or rational fractions.

## Local certificates

A record contains a smooth endpoint, a vector of integer weights $w_i$ and a list of explicit geometric progressions. For a positive integer in the set, take the vector of prime exponents. For any three integer hits of one real GP the same cleared-index identity puts the vectors on a common affine line. For each base point in increasing order the verifier groups every larger point by its primitive integer direction from that base. The primitive directions are obtained by dividing by the positive gcd of all coordinates. Collinear points above the base have the same orientation because the linear functional with coefficients $\log p$ increases strictly. Consequently every set of three or more GP hits is included in a tested group. Groups can be larger than the needed hit sets.

With scale $Q_0$ for the integer weights, check $0\le w_i\le Q_0$ and put $D=\max(2Q_0,\max_G\sum_{i\in G}w_i)$. All unlisted points beyond the current prefix have weight zero. Each normalized weight $2w_i/D$ is at most 1 and the total on any GP is at most 2. The ceiling of the normalized sum therefore bounds the integer cost from below. The checker independently validates every proposed progression by positivity, increasing first step and the identity $x_ix_{i+2}=x_{i+1}^2$. With a singleton for every uncovered prefix point this gives a valid upper cost. Optional search uses numerical LP solutions only to propose records. Neither LP feasibility tolerances nor optimality assumptions enter the verifier.

## Reproduction

Run from the extracted directory with ordinary Python 3.11 or later and assertions enabled.

    python3 -I -B check.py

[check.py](check.py) uses only the Python standard library. The data files and [verification output](numerical.log) are included. The log reports outward rounding in units of $10^{-9}$. The final strict comparisons in the code are exact.

The eight successive cutoffs are 5, 7, 11, 13, 17, 23, 31 and 43. The verifier checks all records in the eight cert-*.json files and the strict rational inequalities
$$
0.357846698<C_1<0.364126672.
$$

The search scripts are optional. [search.py](search.py) uses an interior-point LP solver and [search13.py](search13.py) uses incremental simplex through the SciPy 1.17.0 HiGHS interface for the denser 13-smooth data. The search ran with a single solver thread, Windows Python 3.14.11 and SciPy 1.17.0. The script arguments, in layer order, were

    python -IB search.py 5 40000
    python -IB search.py 7 15000
    python -IB search.py 11 14000
    python -IB search13.py 13 7200
    python -IB search.py 17 12500
    python -IB search.py 23 11000
    python -IB search.py 31 12500
    python -IB search.py 43 10000

Run searches in a scratch copy if desired because they write certificate files beside the scripts. Different numerical libraries or search time limits can propose different candidates. The bundled records suffice to reproduce the exact verification without any LP installation.

