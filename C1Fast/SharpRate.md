# Sharp order for the error of the factorial approximations

**Analytical argument, 30 December 2026.** The upper order and the finite inequalities referenced by name below are proved in Lean. The matching lower order and the limiting coefficients in this note have been checked mathematically by independent workers. They have not been formalized in Lean.

Write $C=C_1$, $A_Y$ for the rational approximation in the [pinned public statement](https://github.com/Fierthraix/geometric-progression-covering/tree/3f17986ea561ac0eb71532c37b06f6f0144a2743/C1), and use natural logarithms. I obtain

$$
\frac{3C-7/8+1/625}{2}
\le \liminf_{Y\to\infty}Y\log Y\,(A_Y-C)
\le \limsup_{Y\to\infty}Y\log Y\,(A_Y-C)
\le C .
$$

In particular $A_Y>C$ eventually and the error is $\Theta(1/(Y\log Y))$. The left coefficient is positive even with the Lean bound $C>341/1000$. The existence or value of a single limiting coefficient remains open here.

## Smooth fibres

Let $Y\ge 2$ be an integer and $P_Y=\prod_{p\le Y}(1-1/p)$ over primes. Write $S_Y(t)$ for the positive integers up to real $t$ supported on primes at most $Y$, including 1 when $t\ge 1$. Let $F_j(S)$ be the minimum total cost of covering $S$ with singleton cost 1 and geometric progression cost $j$. Geometric progressions have real positive start and real ratio strictly greater than one. Put $F=F_2$. Pairing singletons and rounding up gives the actual covering number $\lceil F/2\rceil$ on positive targets. The public result gives $F([N])/(2N)\to C$ for $[N]=\{1,\ldots,N\}$.

Define the uncapped value
$$
B_Y=\frac{P_Y}{2}\int_1^\infty F(S_Y(t))\,\frac{dt}{t^2}.
$$

For $Z\ge Y$ fixed, put $H_Z=\{u\ge1:p\nmid u\text{ for all primes }p\le Z\}$. Then
$$
\lim_{X\to\infty}\frac1X\sum_{u\in H_Z}F(S_Y(X/u))
=\frac{2P_Z}{P_Y}B_Y .
$$
Indeed the cost function is a nondecreasing step function with jumps 0 or 1 at $Y$-smooth integers. The term for a jump at $s$ has normalized multiplicity $\#\{u\in H_Z:u\le X/s\}/X\to P_Z/s$ by periodicity. The bound $1/s$ sums to $1/P_Y$ over all smooth $s$, justifying passage to the limit. Integration sums the same jumps with weights $1/s$. This argument also holds for cardinalities.

When $Z=Y$, scaling each local plan by its cofactor $u$ covers $[N]$, whence $C\le B_Y$. The capped value $A_Y$ is the same integral with smooth targets restricted to divisors of $M=(Y!)^{2Y}$ by [Compression.lean](Compression.lean). Monotonicity and the option to add every omitted point individually give
$$
0\le B_Y-A_Y\le\frac{1-\rho_Y}{2}\le\frac{Y}{2\cdot4^Y},
\qquad
\rho_Y=\prod_{p\le Y}(1-p^{-v_p(M)-1}).
$$
The reciprocal sum of the omitted smooth integers is $(1-\rho_Y)/P_Y$. The exponent bound $v_p(M)\ge2Y$ suffices. Thus $B_Y\to C$.

## Upper bound on the coefficient

[ProductLower.lean](ProductLower.lean) proves, for positive integer cutoffs,
$$
C\ \ge\ A_Y\prod_{Y<p\le Z}(1-p^{-2})-\frac1{2Z}.
$$
The same lower bound with $B_Y$ follows by retaining squarefree rough cofactors as in [Certificates.md](Certificates.md). For the coefficient only the first display is needed. Let $Z\to\infty$ and use $1-\prod(1-x_i)\le\sum x_i$ for $0\le x_i\le1$. The [prime number theorem](https://mathworld.wolfram.com/PrimeNumberTheorem.html) implies
$$
\sum_{p>Y}p^{-2}=-\frac{\pi(Y)}{Y^2}+2\int_Y^\infty\frac{\pi(t)}{t^3}\,dt
\sim \frac1{Y\log Y},
$$
by partial summation and $\int_Y^\infty dt/(t^2\log t)\sim 1/(Y\log Y)$. This gives the upper coefficient since $A_Y\to C$. For comparison [Rate.lean](Rate.lean) proves the explicit absolute bound $\log(4)/(Y\log Y)$ using Chebyshev's inequality for the prime sum of logarithms.

## Constructive saving across three fibres

Fix $c>1$, $Y\ge5$ and $Z=\lfloor cY\rfloor$. Pair consecutive primes in $(Y,Z]$ disjointly, leaving at most one unpaired. Write $\beta=P_Z/P_Y$. For each pair $p<q$ and each $u\in H_Z$, take the three rough cofactors $p^2u,pqu,q^2u$. All selected cofactors are distinct across positions, pairs and $u$, by unique factorization in the band $(Y,Z]$.

In the original uncapped model the local targets after scaling down are nested sets
$$
S_1=S_Y(N/(p^2u))\supseteq S_2=S_Y(N/(pqu))\supseteq S_3=S_Y(N/(q^2u)).
$$
Use an optimal plan with GP price 3 on $S_3$. For each GP copy it separately into each fibre, costing 6 in the doubled cost convention. For each singleton $s$ cover the three targets $p^2us,pqus,q^2us$ with one progression of ratio $q/p$ and cost 2. Pay singletons on the two differences. Thus the new combined doubled cost is at most
$$
2F_3(S_3)+|S_1|+|S_2|-2|S_3|.
$$
The old cost was at least $3F(S_3)$. We may use this bound even if some replacements increase cost. Only the sum of the costs enters the final inequality.

For fixed $Y,Z$ and $X=N/q^2$, the union of the sets $uS_Y(X/u)$ over $u\in H_Z$ consists of the integers up to $X$ with no prime factor in $(Y,Z]$, each exactly once. It has size $\beta X+O_{Y,Z}(1)$. All doubling chains lie in a single fibre. Paying 3 for chains of length at least four and singleton cost otherwise gives total cost equal to the number of these integers not divisible by 8. This is $7\beta X/8+O_{Y,Z}(1)$.

For each odd integer $t$ in $(3X/625,X/125]$ with no prime divisor in the band, the four odd points
$$27t,\ 45t,\ 75t,\ 125t$$
belong to one fibre, have ratio $5/3$, lie above $X/8$, and were all paid as singletons. They lie above $X/8$ since $8\cdot27\cdot3>625$. The quadruples are disjoint since two different parameters in this interval have larger-to-smaller ratio strictly less than $5/3$. Replacing the four singletons by one GP at cost 3 saves one unit per parameter. Periodicity gives $\beta X/625+O_{Y,Z}(1)$ parameters. Consequently
$$
\sum_{u\in H_Z}F_3(S_Y(X/u))\le d\beta X+O_{Y,Z}(1),
\qquad d=7/8-1/625 .
$$

## Limits

For each pair sum the old-cost bound, the new-cost bound and the cardinality differences over $u$. Divide by $2N$ and let $N\to\infty$ for fixed $Y,c$. The saving compared with $B_Y$ yields
$$
B_Y-C\ \ge\ \beta\sum_{(p,q)}
\left[\frac{3B_Y-d}{q^2}
-\frac12\left(\frac1{p^2}+\frac1{pq}-\frac2{q^2}\right)\right].
$$

The total of $p^{-2}-q^{-2}$ over disjoint consecutive pairs is at most $Y^{-2}$ by telescoping. The parentheses are nonnegative and at most $2(p^{-2}-q^{-2})$. Also $2\sum q^{-2}$ differs from the entire prime sum over $(Y,Z]$ by at most $2Y^{-2}$, including the unpaired prime. For fixed $c$, the prime number theorem gives $\sum_{Y<p\le Z}p^{-2}\sim(1-1/c)/(Y\log Y)$ and $\beta\to1$ since $1-\beta\le \pi(Z)/Y$. Multiplying by $Y\log Y$, letting $Y\to\infty$ and then $c\to\infty$ proves the lower coefficient. The exponentially small cap loss does not affect either coefficient.
