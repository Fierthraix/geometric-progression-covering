import Totient
import Mathlib.NumberTheory.ArithmeticFunction.Misc

namespace First.Spectrum
open Finset Filter

theorem divisor_totient {b : ℕ} (p : 0 < b) :
    b ≤ b.divisors.card * b.totient := by
  calc
    b = ∑ i ∈ b.divisors, i.totient := (Nat.sum_totient b).symm
    _ ≤ ∑ _ ∈ b.divisors, b.totient := sum_le_sum fun i hi =>
      Nat.le_of_dvd (Nat.totient_pos.mpr p) (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hi))
    _ = _ := by simp

theorem factor_power {k : ℕ} (pk : 0 < k) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (e+1)^k ≤ (if p < 2^k then k^k else 1)*p^e := by
  split
  next =>
    have v : e+1 ≤ k*(e/k+1) := by
      have := Nat.mod_add_div e k
      have := Nat.mod_lt e pk
      rw [Nat.mul_add,mul_one]
      omega
    refine (Nat.pow_le_pow_left (v.trans (Nat.mul_le_mul_left k Nat.lt_two_pow_self)) k).trans ?_
    rw [mul_pow,← pow_mul]
    exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (by decide : 0<2)
      (Nat.div_mul_le_self e k)).trans (Nat.pow_le_pow_left hp.two_le _))
  next h =>
    rw [one_mul]
    refine (Nat.pow_le_pow_left Nat.lt_two_pow_self k).trans ?_
    rw [← pow_mul,mul_comm,pow_mul]
    exact Nat.pow_le_pow_left (le_of_not_gt h) _

theorem slow_divisors {k : ℕ} (pk : 0 < k) :
    ∃ C : ℕ, ∀ n : ℕ, n.divisors.card ^ k ≤ C*n := by
  refine ⟨(k^k)^(2^k),?_⟩
  intro n
  by_cases z : n = 0
  · simp [z,zero_pow pk.ne']
  rw [Nat.card_divisors z,← prod_pow]
  refine (prod_le_prod (fun i hi => factor_power pk (Nat.prime_of_mem_primeFactors hi) _)).trans ?_
  rw [prod_mul_distrib,← Nat.prod_primeFactors_pow_factorization z,← prod_filter,prod_const]
  have s : n.primeFactors.filter (fun p => p < 2^k) ⊆ range (2^k) :=
    fun _ h => mem_range.mpr (mem_filter.mp h).2
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by positivity)
    ((card_le_card s).trans_eq (card_range _)))

structure Scale (b L : ℕ) : Prop where
  large : 100 ≤ L
  fits : L^48 ≤ b
  tau : ∀ n ≤ 6*b^2, n.divisors.card ≤ L

theorem has_scale : ∀ᶠ b in atTop, ∃ L, Scale b L := by
  obtain ⟨C,h⟩ := slow_divisors (by decide : 0<144)
  filter_upwards [eventually_ge_atTop (100^48:ℕ),eventually_ge_atTop (6*C)] with b hb hc
  let D := range (6*b^2+1)
  let f := fun i : ℕ => i.divisors.card
  refine ⟨max 100 (D.sup f),le_max_left _ _,?_,fun n hn =>
    le_max_of_le_right (le_sup (f:=f) (show n ∈ D from mem_range.mpr (by omega)))⟩
  have all (n) (hn : n ∈ D) : (f n)^48 ≤ b := by
    have l : n ≤ 6*b^2 := Nat.le_of_lt_succ (mem_range.mp hn)
    have u : ((f n)^48)^3 ≤ b^3 := by
      rw [← pow_mul]
      exact (h n).trans ((Nat.mul_le_mul_left _ l).trans (by nlinarith [Nat.mul_le_mul_right (b^2) hc]))
    exact le_of_not_gt fun v => (Nat.pow_lt_pow_left v (by decide : 3≠0)).not_ge u
  obtain ⟨n,hn,e⟩ := exists_mem_eq_sup D (nonempty_range_iff.mpr (by omega)) f
  rw [e,max_def]
  split <;> first | exact hb | exact all n hn

end First.Spectrum
