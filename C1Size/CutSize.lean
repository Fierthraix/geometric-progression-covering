import CutPrice
namespace First.Tiles
open Finset First.Compact Real
open ArithmeticFunction in
theorem cut_size (Y : ℕ) :
    (cut Y).divisors.card ≤ ∏ p ∈ Y.primesLE, (height Y p+1) := by
  have h := sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k:=0) (cut_pos Y).ne'
  simp only [sigma_zero_apply,mul_zero,pow_zero,sum_const,card_range,smul_eq_mul,mul_one] at h
  have sub : (cut Y).primeFactors ⊆ Y.primesLE := by
    intro p hp
    by_contra n
    rw [← Nat.support_factorization,Finsupp.mem_support_iff] at hp
    exact hp (by rw [cut,primeprod (smallPr Y),ite_eq_right n])
  rw [h,prod_subset sub (f:=fun p => (cut Y).factorization p+1)]
  · exact le_of_eq (prod_congr rfl (fun p hp => by rw [cut,primeprod (smallPr Y),ite_eq_left hp]))
  intro p _ hp
  rw [← Nat.support_factorization,Finsupp.notMem_support_iff] at hp
  rw [hp,zero_add]

theorem size_estimate {k Y : ℕ} (n : Y.primesLE.card ≤ k) (u : Y ≤ k^2) :
    (cut Y).divisors.card ≤ (2*Y+1)^k.sqrt * 13^k := by
  let A := Y.primesLE.filter (fun p => p^4 ≤ Y)
  let B := Y.primesLE.filter (fun p => ¬p^4 ≤ Y)
  have f : A ⊆ Icc 1 k.sqrt := by
    intro p hp
    obtain ⟨m,h⟩ := mem_filter.mp hp
    have r : (p*p)^2 ≤ k^2 := by rw [show (p*p)^2 = p^4 by ring]; exact h.trans u
    exact mem_Icc.mpr ⟨(smallPr _ p m).pos,Nat.le_sqrt.mpr
      ((Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp r)⟩
  have l : A.card ≤ k.sqrt := (card_le_card f).trans (by simp [Nat.card_Icc])
  have r : B.card ≤ k := (card_filter_le _ _).trans n
  have a : (∏ p ∈ A, (height Y p+1)) = (2*Y+1)^A.card := by
    rw [← prod_const]
    exact prod_congr rfl fun p hp => by rw [height,ite_eq_left (mem_filter.mp hp).2]
  have b : (∏ p ∈ B, (height Y p+1)) = 13^B.card := by
    rw [← prod_const]
    exact prod_congr rfl fun p hp => by rw [height,ite_eq_right (mem_filter.mp hp).2]
  apply (cut_size Y).trans
  rw [← prod_filter_mul_prod_filter_not _ (fun p => p^4 ≤ Y),a,b]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) l) (Nat.pow_le_pow_right (by decide) r)

theorem count_bits {k Y : ℕ} (n : Y.primesLE.card ≤ k) (u : Y ≤ k^2) (p : 3 ≤ k) :
    (cut Y).divisors.card ≤ 2^(16*k) := by
  apply (size_estimate n u).trans
  have v : (3:ℝ) ≤ k := by exact_mod_cast p
  have w : (0:ℝ) < k := by linarith
  have l : (2:ℝ)*Y+1 ≤ (k:ℝ)^3 := by
    have c : (Y:ℝ) ≤ (k:ℝ)^2 := by exact_mod_cast u
    nlinarith [mul_le_mul_of_nonneg_left v (sq_nonneg (k:ℝ))]
  have a := log_le_log (by positivity : (0:ℝ)<2*Y+1) l
  rw [log_pow] at a
  have b := log_le_sub_one_of_pos (sqrt_pos.mpr w)
  rw [log_sqrt w.le] at b
  have e : (k.sqrt:ℝ) ≤ √(k:ℝ) := by
    apply (le_sqrt (by positivity) w.le).mpr
    rw [sq]
    exact_mod_cast Nat.sqrt_le k
  have c : log 13 ≤ 4*log 2 := by
    have g := log_le_log (by norm_num : (0:ℝ)<13) (by norm_num : (13:ℝ) ≤ 2^4)
    rw [log_pow] at g
    norm_num at g
    exact g
  have h : (1:ℝ)/2 ≤ log 2 := by
    linarith [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)]
  have f : (k.sqrt:ℝ)*log (2*Y+1) ≤ 6*k := by
    calc
      _ ≤ √(k:ℝ)*(6*√(k:ℝ)) := by
        have t : 0 ≤ log (2*(Y:ℝ)+1) := log_nonneg (by simp)
        have g : log (2*(Y:ℝ)+1) ≤ 6*√(k:ℝ) := by norm_num at a; linarith
        exact mul_le_mul e g t (sqrt_nonneg _)
      _ = _ := by nlinarith [sq_sqrt w.le]
  have eq : (2*(Y:ℝ)+1)^k.sqrt * 13^k ≤ (2:ℝ)^(16*k) := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow,Nat.cast_mul,Nat.cast_ofNat]
    linarith [mul_le_mul_of_nonneg_left c w.le,mul_le_mul_of_nonneg_left h w.le]
  exact_mod_cast eq

end First.Tiles
