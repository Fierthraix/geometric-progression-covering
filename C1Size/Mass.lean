import Charge
namespace First.Shell
open Finset Real Chebyshev

theorem split_mass {Y Z W : ℕ} (yz : Y ≤ Z) (zw : Z ≤ W) :
    mass (between Y W) = mass (between Y Z) + mass (between Z W) := by
  have e : between Y W = between Y Z ∪ between Z W := by
    ext p
    simp only [between,mem_union,mem_filter,mem_Ioc]
    grind
  have d : Disjoint (between Y Z) (between Z W) := by
    simp only [disjoint_left,between,mem_filter,mem_Ioc]
    grind
  unfold mass
  rw [e,sum_union d]

theorem mass_interval {Y : ℕ} (hy : 1 < Y) (L : ℕ) :
    mass (between Y (Y*L)) ≤ L*log 4/log Y := by
  have y : (1:ℝ) < Y := by exact_mod_cast hy
  have b : (0:ℝ) < Y := by linarith
  have s : between Y (Y*L) ⊆ (Y*L).primesLE := by
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨(mem_Ioc.mp (mem_filter.mp hp).1).2,(mem_filter.mp hp).2⟩
  have h : mass (between Y (Y*L))*(Y*log Y) ≤ log 4 * (Y*L:ℝ) := by
    calc
      _ ≤ ∑ p ∈ between Y (Y*L), log p := by
        rw [mass,sum_mul]
        apply sum_le_sum
        intro p hp
        have t : (Y:ℝ) ≤ p := by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hp).1).1.le
        rw [div_mul_eq_mul_div,one_mul]
        apply (div_le_iff₀ (b.trans_le t)).mpr
        rw [mul_comm (log _)]
        exact mul_le_mul t (log_le_log b t) (log_pos y).le (b.trans_le t).le
      _ ≤ theta (↑(Y*L:ℕ)) := by
        rw [theta_eq_sum_primesLE_log]
        apply sum_le_sum_of_subset_of_nonneg s
        intro p hp _
        exact log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.pos)
      _ ≤ _ := by
        rw [Nat.cast_mul]
        exact theta_le_log4_mul_x (by positivity)
  apply (le_div_iff₀ (log_pos y)).mpr
  apply le_of_mul_le_mul_left _ b
  linarith

theorem mass_power {Y L : ℕ} (hy : 1 < Y) (hl : 0 < L) (j : ℕ) :
    mass (between Y (Y*L^j)) ≤ j*L*log 4/log Y := by
  induction j with
  | zero => simp [between,mass]
  | succ j ih =>
    have t : Y ≤ Y*L^j := Nat.le_mul_of_pos_right _ (pow_pos hl _)
    have z : Y*L^j ≤ Y*L^j*L := Nat.le_mul_of_pos_right _ hl
    have y : (1:ℝ) < Y := by exact_mod_cast hy
    have v : log (Y:ℝ) ≤ log (↑(Y*L^j:ℕ)) :=
      log_le_log (by linarith) (by exact_mod_cast t)
    have w := (mass_interval (hy.trans_le t) L).trans
      (div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (log_pos (by norm_num)).le)
        (log_pos y) v)
    rw [pow_succ,← mul_assoc,split_mass t z,Nat.cast_succ]
    exact (add_le_add ih w).trans_eq (by ring)

def scaleL (Y : ℕ) := Nat.sqrt (Nat.log 4 Y)

theorem scale_bounds {Y : ℕ} (hy : 4 ≤ Y) :
    0 < scaleL Y ∧ (scaleL Y:ℝ)^2 ≤ log Y ∧ log Y ≤ 8*(scaleL Y:ℝ)^2 := by
  let b := Nat.log 4 Y
  have y : (0:ℝ) < Y := by exact_mod_cast (show 0 < Y by omega)
  have c := Nat.log_pos (by decide : 1 < 4) hy
  have pos := Nat.sqrt_pos.mpr c
  have l : 1 ≤ log 4 := by
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
    push_cast
    linarith [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)]
  have u : log 4 ≤ 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
    push_cast
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have p : (4:ℝ)^b ≤ Y := by exact_mod_cast Nat.pow_log_le_self 4 (by omega : Y ≠ 0)
  have q : (Y:ℝ) ≤ 4^b.succ := by exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 4) Y).le
  have m := log_le_log (by positivity) p
  have n := log_le_log y q
  rw [log_pow] at m n
  have r : (scaleL Y:ℝ)^2 ≤ b := by exact_mod_cast Nat.sqrt_le' b
  have s : (b.succ:ℝ) ≤ 4*(scaleL Y:ℝ)^2 := by
    have g := Nat.lt_succ_sqrt b
    have w : b.succ ≤ 4*b.sqrt^2 := by
      have t : 0 < b.sqrt := pos
      rw [Nat.succ_eq_add_one] at g
      nlinarith
    exact_mod_cast w
  exact ⟨pos,by linarith [mul_le_mul_of_nonneg_left l (Nat.cast_nonneg b)],
    by linarith [mul_le_mul_of_nonneg_left u (Nat.cast_nonneg b.succ)]⟩

end First.Shell

