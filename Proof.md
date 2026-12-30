# Four common terms force a rational power

## Results and sources

**Intersection.** For real $u>0$, $q>1$ and real $v,D$, consider the two sets
$$
G=\{u q^j:j\ge0\},\qquad A=\{v+iD:i\ge0\}
$$
with integer indices. If $q^k$ is irrational for every positive integer $k$, then $|G\cap A|\le3$. The hypotheses allow transcendental $q$.

[Dubickas and Jankauskas (2010)](https://doi.org/10.1007/s00574-010-0025-9) proved three except for a cubic case in which they proved six. The [zbMATH review](https://portal.mardi4nfdi.de/wiki/On_the_intersection_of_infinite_geometric_and_arithmetic_progressions) records their conjectured improvement to three. See also [Jankauskas, p. 98, after Theorem 7.5](https://talpykla.elaba.lt/elaba-fedora/objects/elaba%3A1917005/datastreams/MAIN/content#page=110) and [the 2014 seminar description](https://uwaterloo.ca/pure-mathematics/events/number-theory-seminar-jankauskas-feb-27-2014). Their exception has $q^d=\beta$ for a real cubic $\beta>1$ with nonreal conjugates of modulus different from $\beta$. Such a $q$ cannot have any rational positive power. Otherwise some positive power of $\beta$ would be rational, forcing every conjugate to have modulus $\beta$. The Lean proof of this implication only needs one conjugate of different modulus.

**Covering.** For $u>0$, $q>1$ with no rational positive power let $a_n$ be the minimum number of infinite arithmetic progressions with nonnegative start and positive difference covering the first $n$ terms of $G$. Then
$$
a_n\ge\lceil n/3\rceil,\qquad
C_2=\inf_{u,q}\liminf_{n\to\infty}a_n/n=1/3.
$$
The infimum is attained, and the example has an ordinary limit. This addresses the second constant asked for by [Sanna, p. 2 after Theorem 1.3](https://arxiv.org/pdf/1311.4331#page=2), who gave $1/6\le C_2\le1/2$. The reverse covering constant $C_1$ is a separate question.

## Four-point proof

Assume four common terms exist. Divide by the earliest one, so their geometric indices become $0<a<b<c$ together with 0. Ratios of differences of the arithmetic indices show that
$$
q^j-1=r_j(q^a-1), \qquad r_j\in\mathbb Q,\quad j=0,a,b,c .
$$
For $j=b$ this is a nonzero polynomial equation since $b>a>0$. Thus $q$ is algebraic. Apply any automorphism of the algebraic closure of the rationals and denote the image of $q$ by $z$. Put
$$
h=\frac{z^a-1}{q^a-1}\ne0 .
$$
The numerator is nonzero by injectivity, as $q^a\ne1$. For each of the four indices $z^j=1+h(q^j-1)$. Consequently, at the four positive arguments $T=1,q^a,q^b,q^c$ we have
$$
T^p=1+2\Re(h)(T-1)+|h|^2(T-1)^2,\qquad
p=\frac{\log |z|^2}{\log q}.
$$
This is a genuine quadratic on the right. Subtract it and apply Rolle's theorem twice. There are two distinct positive numbers $s,t$ with
$$
p(p-1)s^{p-2}=2|h|^2=p(p-1)t^{p-2}.
$$
The middle quantity is positive. Thus $p(p-1)\ne0$ and $p=2$, since a nonzero real power is injective on positive arguments. In particular $|z|^2=q^2$.

At $p=2$, subtract $T^2$ and divide by $T-1$ for $T=q^a,q^b$. The resulting linear polynomial vanishes at two distinct arguments. Hence $|h|^2=1$ and $\Re(h)=1$, so $h=1$. This forces every automorphism to fix $q^a$. The fixed field is $\mathbb Q$, contradicting irrationality. In fact, the power with exponent equal to the first gap of the four ordered geometric indices is rational.

The last argument also gives a useful three-point statement. If $q$ has any rational positive power, every conjugate already has modulus $q$. Two nontrivial indices with a rational ratio of gaps then suffice to force $q^a$ rational.

## Sharpness and the covering limit

Choose a root $q$ in $(21/20,2)$ of $X^5-6X+5$. The polynomial is negative at the left endpoint and positive at the right. The root is an algebraic integer and cannot be rational as it lies strictly between 1 and 2. Now
$$
q^5-1=6(q-1).
$$
If $q$ had any rational positive power, the three-point statement with $a=1,b=5$ would imply $q$ rational. Thus this example meets the hypotheses. It gives three common terms in one arithmetic progression, proving sharpness of the intersection bound as well.

For every integer $i\ge0$ use the arithmetic progression with start $u q^{3i}$ and step $u q^{3i}(q-1)$. Its entries at arithmetic positions 0, 1 and 6 have geometric indices $3i,3i+1,3i+5$. These triples cover all nonnegative indices except 2. The first $\lceil n/3\rceil$ progressions, with one extra for index 2, cover the first $n$ terms. Conversely any cover needs at least $\lceil n/3\rceil$ progressions by the intersection bound. Dividing by $n$ proves the limit and the declared value of $C_2$.

## Lean verification and priority

| Proof step | Kernel-checked file |
|---|---|
| Two applications of Rolle's theorem | [FourPoints.lean](FourPoints.lean) |
| Squared moduli and fixed slope | [PowerLine.lean](PowerLine.lean) |
| Algebraicity, conjugation and rationality | [PowerGaps.lean](PowerGaps.lean) |
| Literal set intersection with extended cardinality | [Intersections.lean](Intersections.lean) |
| Cubic-case implication in arbitrary degree | [CubicIntersection.lean](CubicIntersection.lean) |
| Minimum cover size, lower bound and construction of the ratio | [CoverNumber.lean](CoverNumber.lean) |
| Explicit cover, limit and infimum | [Sanna.lean](Sanna.lean) |

A cover is represented by a finite set of start and step pairs. Duplicate progressions can be removed, and one per point always suffices. For $n>0$ this minimum is positive. The value at $n=0$ has no effect on the limit.

An independent check recovered the same four-point proof by taking a third derivative. A second check compared the modulus constraint with the treatment of trinomials in Jankauskas's thesis. Searches for subsequent resolutions used the paper and author names, the exceptional cubic case, arithmetic and geometric progression covering, the arXiv identifier, and indexed citation and publication records. A search of the pinned Lean Pool and Mathlib trees did not locate these statements. These checks do not establish priority. No communication with authors or external publication took place.
