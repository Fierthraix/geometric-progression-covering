import Enclosure
import Mathlib.NumberTheory.Chebyshev
namespace First
open Finset Real Chebyshev
noncomputable section

theorem summation_step {x t : ℝ} (hx : 0 < x) (ht : t ≤ log 4*x) :
    t/x^2 + 2*log 4/(x+1) ≤ t/(x+1)^2 + 2*log 4/x := by
  have c : 0 < log 4 := log_pos (by norm_num)
  field_simp
  linarith [mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ 2*x+1),mul_pos c hx]

theorem weighted_progress {Y Z : ℕ} (yz : Y ≤ Z) :
    (∑ p ∈ between Y (Z+1), log p/(p:ℝ)^2) =
    (∑ p ∈ between Y Z, log p/(p:ℝ)^2) +
      (theta (Z+1:ℝ) - theta Z)/(Z+1:ℝ)^2 := by
  have a (n : ℕ) (h : Y ≤ n) :
      (∑ p ∈ between Y n, log p/(p:ℝ)^2) +
        ∑ p ∈ Y.primesLE, log p/(p:ℝ)^2 = ∑ p ∈ n.primesLE, log p/(p:ℝ)^2 := by
    have e : between Y n = n.primesLE \ Y.primesLE := by
      ext p
      simp only [between,mem_filter,mem_Ioc,mem_sdiff,Nat.mem_primesLE]
      grind
    rw [e,sum_sdiff (Nat.primesLE_mono h)]
  have b := a Z yz
  have c := a (Z+1) (by omega)
  have e : Z+1 ∉ Z.primesLE := fun g => by have := (Nat.mem_primesLE.mp g).1; omega
  rw [← Nat.cast_add_one,theta_eq_sum_primesLE_log,theta_eq_sum_primesLE_log,
    Nat.primesLE_succ]
  rw [Nat.primesLE_succ] at c
  split
  · rename_i h
    rw [ite_eq_left h,sum_insert e] at c
    rw [sum_insert e,add_sub_cancel_right]
    linarith
  · rename_i h
    rw [ite_eq_right h] at c
    rw [sub_self,zero_div]
    linarith

theorem weighted_tail {Y Z : ℕ} (hy : 0 < Y) (yz : Y ≤ Z) :
    (∑ p ∈ between Y Z, log p/(p:ℝ)^2) + 2*log 4/Z ≤
      2*log 4/Y + theta Z/(Z:ℝ)^2 := by
  induction Z, yz using Nat.le_induction with
  | base =>
    simp only [between,Ioc_self,filter_empty,sum_empty,zero_add]
    exact le_add_of_nonneg_right (div_nonneg (theta_nonneg _) (sq_nonneg _))
  | succ z yz ih =>
    have hx : (0:ℝ) < z := by exact_mod_cast hy.trans_le yz
    have s := summation_step hx (theta_le_log4_mul_x hx.le)
    rw [weighted_progress yz,Nat.cast_add_one,sub_div]
    linarith

theorem prime_tail {Y Z : ℕ} (hy : 1 < Y) (yz : Y ≤ Z) :
    (∑ p ∈ between Y Z, 1/(p:ℝ)^2) ≤ 2*log 4/(Y*log Y) := by
  have h : (1:ℝ) < Y := by exact_mod_cast hy
  have z : (0:ℝ) < Z := by exact_mod_cast (by omega : 0 < Z)
  have t : theta Z/(Z:ℝ)^2 ≤ 2*log 4/Z := by
    field_simp
    linarith [theta_le_log4_mul_x z.le, mul_pos (log_pos (by norm_num : (1:ℝ) < 4)) z]
  rw [← div_div]
  apply (le_div_iff₀ (log_pos h)).mpr
  rw [sum_mul]
  calc
    _ ≤ ∑ p ∈ between Y Z, log p/(p:ℝ)^2 := by
      apply sum_le_sum
      intro p hp
      have yp := (mem_Ioc.mp (mem_filter.mp hp).1).1
      rw [div_mul_eq_mul_div,one_mul]
      exact div_le_div_of_nonneg_right (log_le_log (by linarith) (by exact_mod_cast yp.le))
        (sq_nonneg _)
    _ ≤ _ := by linarith [weighted_tail (by omega : 0 < Y) yz]

end
end First
