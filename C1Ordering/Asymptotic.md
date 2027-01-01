# How the rational covering rates approach one half

**Status.** This is a mathematical proof on paper, including the error estimate. Only the expressly identified results in the accompanying README have Lean proofs. The problem is a refinement of [Sanna's first covering question, page 2](https://arxiv.org/pdf/1311.4331#page=2). No claim that the refinement was posed there or that this proof has priority is intended.

Let a real arithmetic progression have start $v>0$ and step $d>0$. Cover its first $n$ terms by geometric progressions of positive start and real ratio greater than one. For $v/d=a/b$ in lowest terms let $H_b$ be the limiting minimum number divided by $n$. Existence and independence of $a$ follow from the accompanying Lean proof. Multiplying targets by $b/d$ gives positive integers in one unit class modulo $b$, starting at $a$. Finitely many missing initial terms have no effect. Count up to a real cutoff $N$, dividing all counts by $N/b$ before passing to the limit at fixed $b$.

**Theorem.** For every $\epsilon>0$ as $b\to\infty$,
$$
\frac12-H_b
=\frac{\log 2}{2}\frac{\varphi(b)}{b^2}\lambda_b
+O_\epsilon(b^{-3/2+\epsilon}),\qquad
\lambda_b=\prod_{p\nmid b}(1-p^{-2}),
$$
where the product is over primes. Equivalently the main term is
$$
\frac{\log 2}{2\zeta(2)b}\prod_{p\mid b}(1+1/p)^{-1}.
$$
This is a relative asymptotic since $\lambda_b\ge1/\zeta(2)$ and $\varphi(b)\ge b/\tau(b)$, with $\tau$ the number of divisors. We use $\tau(h)\ll_\eta h^\eta$ for each $\eta>0$. Indeed $e+1\le 2^e\le p^{\eta e}$ for large primes, and the finitely many remaining primes each cost a bounded factor.

## Endpoint capacity

Allow singleton targets at cost 1 and whole progressions at cost 2, and subtract the optimal cost from the target count to obtain the saving. Rounding half the optimal cost up gives the true cover minimum, since any two distinct positive singletons fit on a progression. Hence the limiting normalized saving is $1-2H_b$. Deleting a target reduces saving by at most 1 and never increases it.

Delete all targets divisible by some $P^3$ with integer $P>b$. Only $P$ coprime to $b$ can occur. The normalized loss has limsup at most $\sum_{P>b}P^{-3}=O(b^{-2})$, since at most $N^{1/3}$ unit rounding errors occur.

Every progression hitting at least three remaining targets hits exactly three, consecutive in the following reduced indexing. Let $g$ be the gcd of the positive differences of occupied indices from the first one. For progression ratio $q$ the number $q^g=P/Q$ in lowest terms is a product of integral powers of ratios of occupied terms by Bézout. Thus $P,Q$ are units modulo $b$ and $P\equiv Q\bmod b$. In particular $P> b$. If the last index is $hg$ past the first, $P^h$ divides the last term. Therefore $h=2$. The triple has the form $(uQ^2,uPQ,uP^2)$ with integral $u$. Assigning each target to one covering item shows that saving is at most the number of disjoint triples. Conversely disjoint triples realize that saving with singletons on the remainder.

Write $u=wz^2$ with $w$ squarefree. Both endpoint roots $zQ,zP$ lie on the same list
$$
r,\ r+b,\ r+2b,\ldots\ \le\sqrt{N/w},
\qquad 1\le r\le b,\quad (r,b)=1,\quad wr^2\equiv a\bmod b .
$$
Each pair $(w,r)$ gives at most half the length of this list rounded down in disjoint triples. This bounds the saving even if we allow all deleted targets as possible endpoints. Pairing adjacent entries beginning at the first attains this endpoint count before checking conflicts with middles. Specifically, for $x=r+2jb$ take
$$
(w x^2,\;w Q(x),\;w(x+b)^2), \qquad Q(x)=x(x+b).
$$
These are genuine triples in the original set whenever $w\le N/(x+b)^2$ is squarefree in the specified unit class. All endpoints are distinct by unique squarefree decomposition.

For fixed $x$, squarefree multipliers in this class have density $\lambda_b/b$ among the integers. Indeed apply the identity $\sum_{h^2\mid w}\mu(h)$ for the squarefree indicator. Each $h$ coprime to $b$ contributes one residue modulo $bh^2$, with the usual $O(\sqrt M)$ total error up to $M$ from rounding and truncation. Therefore the limiting normalized endpoint count in pairs is
$$
K_b=\lambda_b\sum_{\substack{1\le r\le b\\(r,b)=1}}\sum_{j\ge0}(r+(2j+1)b)^{-2}.
$$
Passing from finite root cutoffs to all roots is justified by the uniform normalized bound $b\sum_{x>R}(x+b)^{-2}$ on omitted pairs at fixed $b$. Write $f(t)=\sum_{j\ge0}(t+2j+1)^{-2}$. It is bounded decreasing on $[0,1]$ with integral $\log 2$ by the alternating harmonic series. Möbius inversion on the units and the elementary monotone Riemann sum error give
$$
K_b=\frac{\lambda_b}{b^2}\left(\varphi(b)\log 2+O(\tau(b))\right).
$$

## Removing collisions

For the lower estimate work on the original targets, with no cube deletions. At a finite root cutoff discard a triple for each pair of colliding middles, and discard any triple whose middle meets an endpoint. Bound all normalized counts by taking limsup in $N$ first, and only then removing the root cutoff. The estimates below sum absolutely. We may enlarge the root ranges to all positive integers coprime to $b$ for upper bounds. For a fixed root, requiring a factor $e$ in the multiplier and a bound $w\le C N$ gives normalized density at most $C/e$ by the unit class condition, or zero if $(e,b)>1$.

### Middle against endpoint

Factor $Q(x)=s^2d$ with $d$ squarefree. The square part of $wQ(x)$ has root $y=s\gcd(d,w)=se$, since $w$ is squarefree. To hit an endpoint of root $y$ we must have
$$
wQ(x)\le \frac{4Ny^2}{(y+b)^2}.
$$
For a first endpoint this follows from the paired upper endpoint and holds even without 4. For a second endpoint $y>b$ and the right side exceeds $N$. For each possible $e\mid d$, use $e\mid w$ and $(se+b)^2\ge4seb$ to bound the normalized count by $s/(bQ(x))$. Sum over the divisors of $d$.

Write $\rho(x)$ for the largest integer whose square divides $x$. Since $(x,x+b)=1$, $s\le \rho(x)\sqrt{x+b}$. Also $\sum_{x\le X}\rho(x)\le\sum_{h\le\sqrt X} h\lfloor X/h^2\rfloor\ll X\log(2X)$. On a dyadic block $X\le x<2X$ the bound is consequently
$$
\ll_\eta (X+b)^{2\eta}\frac{\log(2X)}{b\sqrt{X+b}} .
$$
Summation over powers of two $X\ge1$ gives $O_\epsilon(b^{-3/2+\epsilon})$ by taking $\eta$ sufficiently small.

### Middle against middle

At the same $x$, distinct multipliers give distinct middles. For $x<y$ in dyadic blocks $X\le Y$, set
$$
g=\gcd(Q(x),Q(y)),\quad B=Q(x)/g,\quad A=Q(y)/g.
$$
In a collision $wQ(x)=vQ(y)$ we have $B\mid v$, and $v$ determines $w$, giving an upper density of $1/(B(y+b)^2)$. We suppress factors $O_\eta((Y+b)^\eta)$ throughout this block estimate. Divisor estimates with sufficiently small exponents absorb all such factors.

For $B>T>0$, fix $x$ and $B\mid Q(x)$. The condition $g\mid y(y+b)$ permits at most $\tau(g)$ classes modulo $g$, since $g$ is coprime to $b$ and each prime power of $g$ divides just one factor. Thus at most $\tau(g)(Y/g+1)$ choices of $y$ occur. Summing over $x$ and divisors gives the bound
$$
\ll \frac{Y}{(X+b)(Y+b)^2}+\frac{X}{T(Y+b)^2}.
$$

For $B\le T$ first fix $A>B$. Put $c=\gcd(2,b)$, $m=b/c$, $U=(2x+b)/c$, $V=(2y+b)/c$. Then
$$
A U^2-B V^2=(A-B)m^2.
$$
Here $A,B,U,V$ are units modulo $m^2$ since both roots are units modulo $b$ and $(2/c,m)=1$. Thus $U/V$ is restricted to $O_\eta(b^\eta)$ classes modulo $m^2$. For odd prime powers a unit square has at most two roots, and at powers of two at most four. This follows by dividing by any one solution and factoring $z^2-1$, whose two factors have gcd at most two. Apply CRT and the divisor bound, with one class when $m=1$.

Within one class, distinct solutions have distinct real slopes $U/V$ because the displayed equation fixes the positive scale for each slope. Their cross determinant is a nonzero multiple of $m^2$, so slopes differ by $\gg b^2/(Y+b)^2$. They lie in an interval of length $O((X+b)/(Y+b))$. This bounds the number per $A,B$ by $O_\eta(b^\eta(X+b)(Y+b)/b^2)$. As $A\ll B Y(Y+b)/(X(X+b))$, summing with weights $1/(B(Y+b)^2)$ gives
$$
\ll \frac{TY}{Xb^2}.
$$
Choose $T=Xb/((Y+b)\sqrt Y)$, allowing an empty small-$B$ range. The block bound including the suppressed factor becomes
$$
\ll_\eta (Y+b)^\eta\left(
\frac{Y}{(X+b)(Y+b)^2}+\frac{\sqrt Y}{b(Y+b)}
\right).
$$
There are $O(\log(2Y))$ choices of $X\le Y$. Replace $X+b$ by $b$ in the denominator of the first term and sum over dyadic $Y$ below and above $b$. This gives $O_\epsilon(b^{-3/2+\epsilon})$ in total.

Thus $1-2H_b$ is bounded above by $K_b+O(b^{-2})$ and below by $K_b-O_\epsilon(b^{-3/2+\epsilon})$. This proves the theorem.

## Consequences

* For every sufficiently large prime $p$, $H_p<\min(H_{p-1},H_{p+1})$. Indeed both neighbors are even, giving at most $2/3$ for their prime product, whereas $p/(p+1)\to1$. The sequence is neither eventually increasing nor eventually decreasing.
* The set of subsequential limits of $b(1/2-H_b)$ is the entire interval $[0,\log 2/(2\zeta(2))]$. The partial products over consecutive primes tend to zero because $\prod_{p\le X}(1-1/p)^{-1}\ge\sum_{n\le X}1/n$ and the product of $1-1/p^2$ is bounded away from zero. Start arbitrarily far out in the primes and stop just as the product of $p/(p+1)$ falls below any prescribed number strictly between zero and one. Overshoot tends to zero. Use the product of those primes as $b$. Primes alone and primorials give the two ends.

