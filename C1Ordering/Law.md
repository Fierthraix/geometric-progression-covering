# Joint limiting law and limiting frequencies

**Paper proof only.** This section uses the analytical estimate in [Asymptotic.md](Asymptotic.md). The Lean proof of positive lower density in [Ordering.lean](Ordering.lean) has no such dependency. [Martin's theorem on totient comparisons](https://arxiv.org/pdf/math/0603053) is relevant precedent. For a different Euler product problem on prime pairs see [Garcia](https://arxiv.org/abs/2612.21505). The argument below samples all positive integers and needs no prime-pair conjecture.

Take finitely many forms $L_i(n)=a_i n+b_i$ with positive integral slopes, nonnegative integral offsets and $a_i b_j\ne a_j b_i$ for $i\ne j$. Put $D(m)=1/2-H_m$ and $c=(\log 2)/(2\zeta(2))$. Independently at every prime choose $U_p$ uniform modulo $p$. Define
$$
X_i=c\prod_{p:\,L_i(U_p)=0\bmod p}\frac p{p+1}.
$$

**The joint law.** For $n$ uniform on $[1,N]$, the vector $(L_i(n)D(L_i(n)))_i$ converges in distribution to $(X_i)_i$. Equivalently $(nD(L_i(n)))_i$ converges to $(X_i/a_i)_i$.

Indeed the endpoint estimate gives each scaled gap with an additive error tending to zero. For the corresponding prime products truncated at $R$, convergence to the finite random model follows from CRT. For $R$ greater than every slope, $L_i$ has one root modulo each remaining prime. The expected logarithmic loss in the random model is bounded by $\sum_{p>R}p^{-2}$, so the products converge to positive values almost surely. The empirical mean of the loss is at most
$$
\sum_{R<p\le L_i(N)}\left(\frac1p+\frac1N\right)\frac1p
\ \le\ \frac1R+\frac{1+\log L_i(N)}{N}.
$$
These bounds also control the absolute product changes up to the factor $c$, since $1-e^{-u}\le u$ for $u\ge0$. Testing against bounded Lipschitz functions proves both statements, using $n/L_i(n)\to1/a_i$.

**No atoms at ratio boundaries.** Beyond a fixed cutoff $R_0$ exceeding 3, the number of forms, all slopes and all absolute pair determinants, the roots are distinct modulo every prime. For a fixed pair $i\ne j$, the multiplier of $X_i/X_j$ at each such prime is $p/(p+1)$ or its inverse with probability $1/p$ each, and 1 otherwise. Distinct finite vectors of these choices give distinct products. After cancelling equal choices, the largest remaining prime cannot divide any smaller participating prime or its successor because the primes under consideration are odd. Its valuation detects a difference. Thus the largest point probability for the finite block $R_0<p\le R$ is $\prod(1-2/p)$, tending to zero by divergence of the reciprocal primes. Conditioning on every variable outside this block proves atomlessness of the ratio. The same argument gives atomless marginals. Consequently every finite combination of strict pairwise factor comparisons has an ordinary natural density given by its probability for $(X_i/a_i)_i$ when applied to the unscaled gaps. Each pairwise equality has density zero. This argument does not apply to proportional forms.

**Support and positivity.** For each choice of the finitely many residues $U_p$ up to $R_0$, write $c_i$ for the corresponding truncated product including $c$. The support of $(X_i)_i$ is exactly the union of the closed boxes $\prod_i[0,c_i]$. Containment follows from monotonicity. To approximate any interior point, choose a sufficiently late finite interval of large primes for the first coordinate. Assign its primes to the first root until the partial product passes the desired value. The logarithmic step tends to zero and the sum of steps diverges. Proceed with later disjoint intervals for the other coordinates, assigning unused primes to no root, which is possible since $p$ exceeds the number of forms. This entire finite prescription has positive probability. Extend the cutoff by unused primes if needed until the expected remaining logarithmic loss summed over coordinates is smaller than half the tolerance. Independence and Markov's inequality give positive probability for the specified approximation. Closure gives the full boxes. In particular every requested ordering with arbitrarily large fixed factors has positive limiting frequency, in agreement with the separate lower density theorem.

**Symmetry for pairs of translates.** For $m=n+s$ and $m'=n+t$ with distinct nonnegative shifts, swapping the two residues $-s,-t$ modulo each prime preserves the model. The atomless ratio therefore gives ordinary density $1/2$ for $H_m<H_{m'}$ and likewise for the reverse comparison. The joint dependence for longer blocks is governed by all residue collisions at small primes.

