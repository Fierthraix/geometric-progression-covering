import Refined
namespace First
open Finset

/-- Cost oracle for a prefix of divisors, evaluated only at the divisor sites.
The predecessor is the largest smaller divisor or zero if the prefix is empty. -/
def previous (M s : ℕ) : ℕ :=
  (M.divisors.filter fun d => d < s).sup id

def evaluate (M : ℕ) (billAt : ℕ → ℕ) : ℚ :=
  (M.totient:ℚ)/(2*M) * ∑ s ∈ M.divisors,
    ((billAt s : ℚ) - (billAt (previous M s):ℚ))/s

theorem previous_set {M s : ℕ} (hs : s ∈ M.divisors) :
    localSet M (previous M s) = localSet M (s-1) := by
  have pos := Nat.pos_of_mem_divisors hs
  have h : previous M s ≤ s-1 := by
    apply Finset.sup_le
    intro d hd
    exact Nat.le_sub_one_of_lt (mem_filter.mp hd).2
  apply Subset.antisymm (filter_subset_filter _ (Icc_subset_Icc_right h))
  intro d hd
  obtain ⟨a,b⟩ := mem_filter.mp hd
  obtain ⟨p,u⟩ := mem_Icc.mp a
  have v : d ∈ M.divisors := Nat.mem_divisors.mpr ⟨b,(Nat.mem_divisors.mp hs).2⟩
  have w : d ≤ previous M s := le_sup (f:=id) (mem_filter.mpr ⟨v,by omega⟩)
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨p,w⟩,b⟩

theorem evaluate_correct {M : ℕ} (b : ℕ → ℕ)
    (h : ∀ i, b i = localBill M i) : evaluate M b = divisorValue M := by
  rw [evaluate,prefix_exact,prefixMass]
  congr 1
  apply sum_congr rfl
  intro s hs
  simp only [h,localBill,previous_set hs]

/-- Universal exact evaluator, still exponential in the local cover problem. -/
def compressedEval (Y : ℕ) : ℚ :=
  let M := modulus Y 1
  evaluate M (fun n => solve M (M.divisors.filter fun d => d ≤ n))

theorem compressedEval_correct (Y : ℕ) : compressedEval Y = approxC Y := by
  rw [compressed]
  apply evaluate_correct
  intro i
  let M := modulus Y 1
  have hm : 0 < M := modpos Y 1
  have e : (M.divisors.filter fun d => d ≤ i) = localSet M i := by
    ext d
    constructor
    · intro h
      obtain ⟨s,u⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors s,u⟩,(Nat.mem_divisors.mp s).1⟩
    · intro h
      obtain ⟨a,b⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨b,hm.ne'⟩,(mem_Icc.mp a).2⟩
  rw [e]
  apply finite_correct
  intro x hx
  obtain ⟨a,d⟩ := mem_filter.mp hx
  exact mem_Icc.mpr ⟨(mem_Icc.mp a).1,Nat.le_of_dvd hm d⟩

/-- Polynomial-size row calculation for two-prime prefixes. -/
def gridEval (p q A B : ℕ) : ℚ := evaluate (p^A*q^B) (Grid.prefixCost p q A B)

theorem gridEval_correct {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (A B : ℕ) : gridEval p q A B = divisorValue (p^A*q^B) :=
  evaluate_correct _ fun i => (Grid.prefix_correct hp hq ne _ _ i).symm

/-- Direct two-prime evaluation, without even constructing the divisor set. -/
def twoPrimeEval (p q A B : ℕ) : ℚ :=
  (1-1/(p:ℚ)^2) * (1-1/(q:ℚ)^(min A B + 1)) / 2

theorem twoPrimeEval_correct {p q A B : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p < q)
    (ha : 0 < A) (hb : 0 < B) : twoPrimeEval p q A B = divisorValue (p^A*q^B) :=
  (Grid.closed hp hq pq ha hb).symm

theorem check_four : approxC 4 = 9841/26244 := by
  rw [compressed,show modulus 4 1 = 2^24 * 3^8 by decide,
    Grid.closed Nat.prime_two Nat.prime_three (by decide) (by decide) (by decide)]
  norm_num

end First
