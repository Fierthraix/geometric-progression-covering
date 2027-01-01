import Signed
namespace First.Pairs
open Finset Filter Real Chebyshev

theorem theta_band (Y : ℕ) : theta (4*Y:ℝ) - theta Y = ∑ p ∈ band Y, log p := by
  have u : (Y:ℕ) ≤ 4*Y := by omega
  have h : band Y = (4*Y).primesLE \ Y.primesLE := by
    ext p
    simp only [band,between,mem_filter,mem_Ioc,Finset.mem_sdiff,Nat.mem_primesLE]
    grind
  have r : (4*(Y:ℝ)) = ↑(4*Y:ℕ) := by push_cast; rfl
  rw [r,theta_eq_sum_primesLE_log,theta_eq_sum_primesLE_log,h,sub_eq_iff_eq_add]
  exact (sum_sdiff (Nat.primesLE_mono u)).symm

theorem sparse_band : ∀ᶠ Y : ℕ in atTop, 100*(band Y).card ≤ Y := by
  have t : Tendsto (fun Y : ℕ => log Y) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [t.eventually (eventually_gt_atTop (400*log 4)),eventually_gt_atTop (0:ℕ)]
    with Y h hy
  have p : (0:ℝ) < Y := by exact_mod_cast hy
  have v : ((band Y).card:ℝ) * log Y ≤ log 4*(4*Y) := by
    calc
      _ = ∑ _i ∈ band Y, log Y := by simp
      _ ≤ ∑ i ∈ band Y, log i := sum_le_sum fun i hi =>
        log_le_log p (by exact_mod_cast (data hi).1.le)
      _ ≤ _ := by rw [← theta_band]; linarith [theta_nonneg Y,
        theta_le_log4_mul_x (by positivity : 0 ≤ 4*(Y:ℝ))]
  have l := log_pos (by norm_num : (1:ℝ)<4)
  have b := mul_le_mul_of_nonneg_left h.le (Nat.cast_nonneg (α:=ℝ) (band Y).card)
  have r : 100*((band Y).card:ℝ) ≤ Y := by
    apply le_of_mul_le_mul_right _ l
    linarith
  exact_mod_cast r

theorem theta_lower {n : ℕ} (hn : 7 ≤ n) : (n:ℝ)*log 2 ≤ psi n := by
  have a : (2:ℝ)^n ≤ n.lcmUpto := by exact_mod_cast two_pow_le_lcmUpto hn
  rw [psi_eq_log_lcmUpto,← log_pow]
  exact log_le_log (by positivity) a

theorem many_band : ∀ᶠ Y : ℕ in atTop, (Y:ℝ)/8 ≤ (((band Y).card:ℝ)-9601)*log Y := by
  obtain ⟨C,g⟩ := psi_sub_theta_le_mul_sqrt
  have t : Tendsto (fun Y : ℕ => √(Y:ℝ)) atTop atTop := tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [t.eventually (eventually_ge_atTop (8*C+160000)),eventually_ge_atTop (4:ℕ)]
    with Y h hy
  have v : (4:ℝ) ≤ Y := by exact_mod_cast hy
  have p : (0:ℝ) < Y := by linarith
  have l : theta (4*Y:ℝ) - theta Y ≤ ((band Y).card:ℝ) * (2*log Y) := by
    rw [theta_band]
    refine (sum_le_sum (fun i (hi : i ∈ band Y) => (show log (i:ℝ) ≤ 2*log Y from ?_))).trans
      (by simp)
    have u := (data hi).2.2.1.pos
    have r : (i:ℝ) ≤ 4*Y := by exact_mod_cast (data hi).2.1
    refine (log_le_log (by positivity) r).trans ?_
    rw [log_mul (by norm_num) p.ne']
    linarith [log_le_log (by norm_num : (0:ℝ)<4) v]
  have a := theta_lower (by omega : 7 ≤ 4*Y)
  push_cast at a
  have b := g (4*Y)
  rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 4),show √(4:ℝ) = 2 by rw [show (4:ℝ) = 2^2 by norm_num,sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]] at b
  have c := theta_le_log4_mul_x p.le
  rw [show (4:ℝ) = 2^2 by norm_num,log_pow] at c
  push_cast at c
  have d := mul_le_mul_of_nonneg_right h (sqrt_nonneg (Y:ℝ))
  rw [← sq,sq_sqrt p.le] at d
  have e := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
  have f := mul_le_mul_of_nonneg_right e p.le
  have u := log_le_sub_one_of_pos (sqrt_pos.mpr p)
  rw [log_sqrt p.le] at u
  linarith [sqrt_nonneg (Y:ℝ)]

end First.Pairs
