# Prescribed orderings of Sanna's limiting covering rates

**31 December 2026 · arithmetic claim 15 · local extension of C1Endpoint**

For real start $v>0$ and step $d>0$, cover the first $n$ terms by the fewest infinite geometric progressions of positive real start and ratio greater than one. If $v/d=a/b$ in lowest terms, the limiting covering fraction exists and equals $H_b$. See [Convergence.lean](Convergence.lean) and [Spectrum.lean](Spectrum.lean). This refines the setting of [Sanna's first question, page 2](https://arxiv.org/pdf/1311.4331#page=2), which asks for the infimum over progressions. The pinned prior [C1 result](https://github.com/Fierthraix/geometric-progression-covering/tree/3f17986ea561ac0eb71532c37b06f6f0144a2743/C1) is unchanged.

## Checked result

Write $D(b)=1/2-H_b$. Take any finite list $L_i(n)=a_i n+b_i$ with positive integer slopes and nonnegative integer offsets. Then the following are equivalent.

* For every fixed $C>0$ the positive integers $n$ satisfying $D(L_i(n))>C D(L_j(n))$ simultaneously for every $i<j$ have positive lower natural density.
* For every $i<j$, $a_ib_j\ne a_jb_i$.

In particular every permutation of a block of $k$ consecutive values $H_{n},\ldots,H_{n+k-1}$ occurs with positive lower density, for each $k$. See First.Ordering.affine_criterion and First.Ordering.consecutive in [Ordering.lean](Ordering.lean). The criterion concerns arbitrary prescribed factors. Proportional forms may still admit a strict ordering for particular factors.

The predicate positiveDensity in [LowerDensity.lean](LowerDensity.lean) requires a fixed positive integer $K$ with at least $N/K$ successes in $[0,N)$ for all sufficiently large $N$. All final assertions require $n>0$.

## Method and precedent

[Greg Martin, Theorem 1](https://arxiv.org/pdf/math/0603053) already establishes the simultaneous totient inequality mechanism, even permitting integer offsets. The application to GP coverings uses the order bounds from [Endpoint.lean](Endpoint.lean),
$$
\frac{\varphi(b)}{1152b^2}\le D(b)\le\frac{\varphi(b)}{b^2}
$$
for all sufficiently large $b$. This archive includes the full proof, along with a direct formal argument for the needed totient estimates. No priority claim is made for the application.

[PrimeLists.lean](PrimeLists.lean) chooses disjoint finite sets of large primes whose Euler factors have arbitrarily separated products. [Preset.lean](Preset.lean) imposes their divisibility by CRT, using the determinant condition to keep the assignments disjoint. [Remaining.lean](Remaining.lean) and [Mean.lean](Mean.lean) bound the mean reciprocal sum of uncontrolled large prime factors. After fixing the progression, at least half of its parameters have simultaneous control, giving positive lower density. [Proportional.lean](Proportional.lean) proves the converse by bounded divisibility and supermultiplicativity of the totient. An independent reviewer checked the precise density definition, the role of Martin's theorem, the quantifiers and the converse.

## Analytical refinement

[Asymptotic.md](Asymptotic.md) and [Law.md](Law.md) are separate mathematical proofs. They give a leading asymptotic, a joint limiting law with explicit support, ordinary densities for the comparisons and density exactly $1/2$ for either strict ordering of two distinct fixed translates. These refinements have **not** been verified by Lean. The kernel-checked theorems assert positive lower density and the exact criterion above.

## Reproduction

Replay in the extracted folder with Lean 4.36.0 at 611c117b and [Mathlib fc4f59e5](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) from [Lean Pool fe4ae180](https://github.com/LeanPool/lean-pool/tree/fe4ae180880786344abaeff253be34ce33a7915b).

    sha256sum -c SHA256SUMS.txt
    bash verify.sh

The default uses the local read-only toolchain. Elsewhere set LEAN_BIN and MATHLIB_LEAN_PATH as in [lean.sh](lean.sh). [verify.sh](verify.sh) compiles sequentially into a fresh local directory with two threads, 120 seconds per module and warnings as errors. All 347 audited theorems use only propext, Classical.choice and Quot.sound. See the [replay log](rebuild.log), [statement checks](examples.txt) and [axiom report](axioms.txt).
