import TwoCosts
import Mathlib.NumberTheory.ArithmeticFunction.Misc

namespace First.Compact
open Finset First.Shell ArithmeticFunction

theorem reciprocal_sum {n : ℕ} (p : 0 < n) :
    recip n.divisors = (↑(∏ q ∈ n.primeFactors, ∑ i ∈ range (n.factorization q+1), q^i):ℚ) / n := by
  have u := sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k:=1) p.ne'
  simp only [mul_one,sigma_one_apply] at u
  rw [← u,Nat.cast_sum,sum_div,← Nat.sum_div_divisors n (fun i => (i:ℚ)/n)]
  apply sum_congr rfl
  intro d hd
  have a : (n:ℚ) ≠ 0 := by exact_mod_cast p.ne'
  have b : (d:ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
  have e : (↑(n/d):ℚ)*d = n := by exact_mod_cast Nat.div_mul_cancel (Nat.mem_divisors.mp hd).1
  exact (div_eq_div_iff b a).mpr (by rw [one_mul,e])

theorem reciprocal_prim {D : Targets} (pr : Pr D) :
    recip (prim D).divisors = (↑(∏ q ∈ D, (q+1)):ℚ) / prim D := by
  have e : (prim D).primeFactors = D := Nat.primeFactors_prod pr
  rw [reciprocal_sum (prim_pos pr),e]
  congr 2
  apply prod_congr rfl
  intro q hq
  rw [prim_val pr,ite_eq_left hq]
  simp [sum_range_succ,add_comm]

theorem modfac (Z : ℕ) : (modulus Z 1).primeFactors = Z.primesLE := by
  ext p
  rw [Nat.mem_primeFactors,Nat.mem_primesLE]
  constructor
  · rintro ⟨u,d,_⟩
    exact ⟨prime_small u d,u⟩
  rintro ⟨l,u⟩
  exact ⟨u,prime_mod (u.pos.trans_le l) u l (Nat.coprime_one_right _),(modpos Z 1).ne'⟩

def expo (Z p : ℕ) := (2*Z) * (∑ i ∈ Icc 1 Z, i.factorization p)
def sigmaM (Z : ℕ) := ∏ p ∈ Z.primesLE, (p^(expo Z p+1)-1)/(p-1)
def alpha (Z : ℕ) : ℚ := ∏ p ∈ Z.primesLE, (1 - (p:ℚ)⁻¹)

theorem expo_eq (Z p : ℕ) : (modulus Z 1).factorization p = expo Z p := by
  have e : base Z 1 = ∏ i ∈ Icc 1 Z, i := by simp [base]
  rw [modulus,Nat.factorization_pow,Finsupp.smul_apply,e,
    Nat.factorization_prod (g:=fun i => i)
      (fun i hi => (show 0 < i from (mem_Icc.mp hi).1).ne'),Finsupp.finsetSum_apply]
  rfl

theorem reciprocal_mod (Z : ℕ) :
    recip (modulus Z 1).divisors = (sigmaM Z:ℚ) / modulus Z 1 := by
  rw [reciprocal_sum (modpos Z 1),modfac,sigmaM]
  congr 2
  apply prod_congr rfl
  intro p hp
  rw [expo_eq,Nat.geomSum_eq (smallPr Z p hp).two_le]

theorem alpha_eq (Z : ℕ) :
    ((modulus Z 1).totient:ℚ)/(2*modulus Z 1) = alpha Z / 2 := by
  rw [Nat.totient_eq_mul_prod_factors,modfac,alpha]
  have u : (modulus Z 1:ℚ) ≠ 0 := by exact_mod_cast (modpos Z 1).ne'
  field_simp

def weight (Y Z h : ℕ) : ℚ :=
  let D := between Y Z
  (↑(∏ q ∈ D, (q+1)):ℚ) / prim D - recip ((low Y Z h).filter (· ∣ prim D))

theorem weight_eq (Y Z h : ℕ) : weight Y Z h = recip (high Y Z h) := by
  rw [reciprocal_high,reciprocal_prim (shellPr Y Z)]
  rfl

end First.Compact
