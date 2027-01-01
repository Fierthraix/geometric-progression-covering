# Sharp dependence on the number of elements in a multiplicative tile

**31 December 2026 · arithmetic claim 15 · extension of C1Support**

A positive integer set $S$ is a multiplicative tile here if it is finite and there exists a set $R$ of positive integers such that every positive integer has a unique factorization $rs$ with $r\in R$ and $s\in S$. For such a set define
$$
W(S)=\sum_{s\in S}\frac1s,\qquad
P(S)=\sum_{s\in S}\frac{F(S\cap[1,s])-F(S\cap[1,s))}{s},
\qquad f(S)=\frac{P(S)}{2W(S)}.
$$
Here $F$ is the minimum cost of a cover by singletons at price 1 and real geometric progressions at price 2. Pairing singleton targets gives the ordinary cover number $\lceil F/2\rceil$. Let $\mathcal D(m)$ denote the positive divisors of $m$.

[First.Tiles.variational](TileLimit.lean) proves
$$
\boxed{\displaystyle C_1=\inf_{S\ {\rm tile}} f(S)=
 \inf_{m\ge1} f(\mathcal D(m)),\qquad C_1<f(S)\ \text{for every finite tile}.}
$$

Define $g(n)$ as the infimum of $f(S)$ over all multiplicative tiles of at most $n$ elements. There is no restriction on the size or number of primes occurring in those elements. A two-element tile such as $\{1,m\}$ with $m>1$ can already involve arbitrarily many primes, so a bound for fixed prime supports does not suffice.

The main result [First.Tiles.size_bounds and cardinal_theta](Cardinal.lean) holds for all sufficiently large $n$. Put $H(n)=\log n\,(\log\log n)^2$ with natural logarithms. Then
$$
\boxed{\displaystyle
\frac{1}{5160000000\,H(n)}\le g(n)-C_1
\le\frac{1024(\log4+1)}{H(n)}.}
$$
In particular, $g(n)-C_1=\Theta(1/H(n))$. This quantifies an obstruction for the entire variational family. It gives no general lower bound for algorithms that use different shapes on different groups or share work across groups.

## Minimal factors and their products

Call the nonunit elements of $S$ minimal under divisibility its atoms, with set $A$. Every positive integer divisible by no atom is in the complement $R$. Distinct atoms $m,n$ are coprime. Otherwise with $d=\gcd(m,n)>1$, the equality $m(n/d)=n(m/d)$ gives two representations because both proper quotients belong to $R$.

[FirstGap.lean](FirstGap.lean) and [AtomCube.lean](AtomCube.lean) establish the following finite property. For $m\in A$ take the least $r$ for which $m^r\notin S$. Then $r\ge2$ and $m^r\in R$. Indeed, any $S$-divisor of $m^r$ equals $m^i$ with $i<r$, since after taking out its maximal power of $m$ the residual is atom-free. Uniqueness forces that residual to be 1. In factoring $m^r$ no positive $i<r$ is possible, as the complementary power would belong to both $R$ and $S$.

Every product $P$ of distinct atoms is in $S$. Induct on the number of factors. For any factor $m$ we have $P/m\in S$. If $P\in R$, the equality $(P/m)m^r=m^{r-1}P$ contradicts uniqueness. A proper nonunit $S$-divisor of $P$ is the product of the atoms dividing it, since the residual is again atom-free and the product belongs to $S$ by induction. Thus the complementary factor would be a nonunit in both $S$ and $R$. Distinct subsets give distinct products by coprimality. Consequently
$$
2^{|A|}\le|S|,\qquad
W(S)\ge\prod_{m\in A}(1+1/m).
$$
This elementary route was suggested by an independent analytical reviewer. No classification theorem for direct factors is assumed.

## Lower bound

The argument works in finite divisor sets. Fix $Y\ge1$ and a sufficiently large $Z\ge4Y$ containing the prime support of $S$. Put $M=(Z!)^{2Z}$, $\alpha=\prod_{p\le Z}(1-1/p)$ over primes, and $T=R\cap\mathcal D(M)$. For $J\subseteq T$ let
$$
B(J)=W(J)f(S)-P(JS)/(2W(S)).
$$
This is the saving obtained by jointly covering the translated copies. It is nonnegative and superadditive over disjoint unions, by summation by parts on prefixes. [Ledger.lean](Ledger.lean) proves
$$
\alpha W(S)B(T)\le f(S)-A_Z,
\qquad A_Z=\alpha P(\mathcal D(M))/2.
$$
The copies cover $\mathcal D(M)$ and lie disjointly in $\mathcal D(M\prod S)$. The latter set has reciprocal mass at most $1/\alpha$ by complete coprime periods. By [Sharp.lean](Sharp.lean) we may choose $Z$ with $A_Z>C_1$.

Let $U$ be the divisors of $M$ avoiding every atom and every prime in the band $(Y,4Y]$. In a divisor-closed set, deleting multiples of $m$ retains at least a fraction $1-1/m$ of the weight. By [Harmonic.lean](Harmonic.lean) and [Ledger.lean](Ledger.lean),
$$
\alpha W(S) W(U)\ge 1/16 .
$$
Indeed, $\alpha W(\mathcal D(M))\ge1/2$, the atom factors after multiplication by $W(S)$ give at least $\prod_{m\in A}(1-1/m^2)\ge1/2$, and the band factors give at least $1/4$ by comparison with the telescoping product over all integers in the band.

Mark one band prime dividing each atom that meets the band. Pair the remaining band primes in ascending order. For $p<q$ in a pair, all labels in $J=\{p^2,pq,q^2\}U$ belong to $T$. An atom with a band prime divisor would need the missing marked prime. Every other atom would have to divide the element of $U$. Label sets of distinct pairs are disjoint because the only band prime divisors come from that pair. See [Mark.lean](Mark.lean).

At each prefix, for every $u\in U$ and $s\in S$ with $p^2us$ in range, use the GP $(p^2us,pqus,q^2us)$. Since $f(S)>0.341$, [Benefits.lean](Benefits.lean) gives
$$
B(J)\ge W(U)(1.02/q^2-1/p^2).
$$
The loss from unequal primes telescopes. [Collect.lean](Collect.lean) proves $B(T)\ge W(U)(\sum_{p\text{ unmarked}}1/(100p^2)-2/Y^2)$, with the sum restricted to the band. For $|S|\le2^k$ and a band containing at least $3200+2k$ primes this gives $f(S)-C_1\ge k/(25600Y^2)$. Taking $Y=\lceil128k\log k\rceil$ works eventually by the Chebyshev estimates of [Band.lean](Band.lean). The resulting lower bound is $1/(430000000 k\log^2 k)$ in [SizeLower.lean](SizeLower.lean).

## Upper bound

For $Y\ge6$ take the divisor tile of
$$
N=\prod_{p\le Y}p^{e_p},\qquad
e_p=\begin{cases}2Y & p^4\le Y,\\12& p^4>Y.\end{cases}
$$
Each overflow $p^{e_p+1}$ is at least $Y^3$, so the discarded harmonic fraction of $\mathcal D((Y!)^{2Y})$ is at most $1/Y^2$. Together with the previous bound on $A_Y$, [CutPrice.lean](CutPrice.lean) gives $f(\mathcal D(N))-C_1\le(\log4+1)/(Y\log Y)$.

Take $Y=\lfloor k\log k/4\rfloor$. Eventually $k\le Y\le k^2$, $Y\ge k\log k/8$ and $\pi(Y)\le k$. At most $\sqrt k$ primes use the long exponent range, so $|\mathcal D(N)|\le (2Y+1)^{\lfloor\sqrt k\rfloor}13^k\le 2^{16k}$. See [CutSize.lean](CutSize.lean). [BitBound.lean](BitBound.lean) and [Cardinal.lean](Cardinal.lean) use $k=\lfloor\log_2 n\rfloor+1$ in the lower bound and $k=\lfloor(\log_2 n)/16\rfloor$ in the upper bound. Rounding is included in the constants.

## Source and verification

[Carlo Sanna's question on page 2](https://arxiv.org/pdf/1311.4331#page=2) concerns the infimum of the lower limiting covering fraction over arithmetic progressions. The first term is nonnegative and the step positive. The GPs have positive real starts and ratios greater than one. A zero first term precludes a cover. [Statement.lean](Statement.lean) checks that feasibility is equivalent to positivity and records the original infimum. The [public snapshot](https://github.com/Fierthraix/geometric-progression-covering/tree/3f17986ea561ac0eb71532c37b06f6f0144a2743/C1) gives ordinary interval attainment and the rational approximations $A_Y$. Related discussions include [MathOverflow 173047](https://mathoverflow.net/q/173047) and [McNew on smooth integers for GP avoidance](https://arxiv.org/pdf/1310.2277#page=8). I found no matching size estimate in targeted follow-up searches. No priority claim is made.

Related background on multiplicative complementing systems appears in [MathOverflow 59322](https://mathoverflow.net/q/59322). The cardinality tradeoff is an application developed here. Two reviewers independently explored lower and upper bounds. The elementary approach above has been checked in Lean. Stronger leading constants suggested analytically remain outside this result. The previous archive C1Support remains unchanged. In this continuation the two auxiliary lemmas in [SuppMass.lean](SuppMass.lean) are generalized and [PairCost.lean](PairCost.lean) uses those more general versions.

Replay in the extracted folder with Lean 4.36.0 at 611c117b and [Mathlib fc4f59e5](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) from [Lean Pool fe4ae180](https://github.com/LeanPool/lean-pool/tree/fe4ae180880786344abaeff253be34ce33a7915b).

    sha256sum -c SHA256SUMS.txt
    bash verify.sh

The default uses the local read-only toolchain. Elsewhere set LEAN_BIN and MATHLIB_LEAN_PATH as in [lean.sh](lean.sh). [verify.sh](verify.sh) compiles sequentially into a fresh local directory with two threads, 120 seconds per module and warnings as errors. All 484 audited theorems use only propext, Classical.choice and Quot.sound. See the [replay log](rebuild.log), [statement checks](examples.txt) and [axiom report](axioms.txt).
