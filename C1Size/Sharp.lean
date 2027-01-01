import Band
namespace First
open Filter Topology ReverseCover Real Asymptotics

/-- Effective constants in the eventual signed two-sided error estimate. -/
theorem signed_rate : ∀ᶠ Y : ℕ in atTop,
    1/(51200*(Y:ℝ)*log Y) ≤ (approxC Y:ℝ) - C₁ ∧
    (approxC Y:ℝ) - C₁ ≤ log 4/(Y*log Y) := by
  have h := exact_limit.eventually (lt_mem_nhds
    (by linarith [strong_lower] : (34:ℝ)/100 < C₁))
  filter_upwards [h,Pairs.sparse_band,Pairs.many_band,eventually_ge_atTop (2:ℕ)]
    with Y high sparse many hy
  have y : (1:ℝ) < Y := by exact_mod_cast hy
  have l := log_pos y
  have m := many.trans (mul_le_mul_of_nonneg_right (Pairs.signed_lower hy sparse high) l.le)
  refine ⟨?_,by linarith [log_lower hy]⟩
  apply (div_le_iff₀ (by positivity : 0 < 51200*(Y:ℝ)*log Y)).mpr
  apply le_of_mul_le_mul_left _ (by linarith : (0:ℝ) < Y)
  linarith

/-- Sharp order, with the sign fixed eventually. The infimum is the one for
feasible nonnegative arithmetic starts and positive real steps. -/
theorem sharp_source :
    (∀ᶠ Y : ℕ in atTop, sInf Source.values < (approxC Y:ℝ)) ∧
    (fun Y : ℕ => (approxC Y:ℝ) - sInf Source.values) =Θ[atTop]
      (fun Y : ℕ => (1:ℝ)/(Y*log Y)) := by
  rw [Source.all_values]
  have sign : ∀ᶠ Y : ℕ in atTop, C₁ < (approxC Y:ℝ) := by
    filter_upwards [signed_rate,eventually_gt_atTop (1:ℕ)] with Y h hy
    have l := log_pos (by exact_mod_cast hy : (1:ℝ) < Y)
    exact sub_pos.mp (lt_of_lt_of_le (by positivity) h.1)
  refine ⟨sign,isBigO_iff.mpr ⟨log 4,?_⟩,isBigO_iff.mpr ⟨51200,?_⟩⟩
  · filter_upwards [signed_rate,sign,eventually_gt_atTop (1:ℕ)] with Y h s hy
    have l := log_pos (by exact_mod_cast hy : (1:ℝ) < Y)
    change ‖(approxC Y:ℝ) - C₁‖ ≤ log 4 * ‖(1:ℝ)/(Y*log Y)‖
    rw [norm_of_nonneg (sub_nonneg.mpr s.le),norm_of_nonneg (by positivity : 0 ≤ (1:ℝ)/(Y*log Y))]
    exact h.2.trans_eq (by ring)
  · filter_upwards [signed_rate,sign,eventually_gt_atTop (1:ℕ)] with Y h s hy
    have l := log_pos (by exact_mod_cast hy : (1:ℝ) < Y)
    change ‖(1:ℝ)/(Y*log Y)‖ ≤ 51200 * ‖(approxC Y:ℝ) - C₁‖
    rw [norm_of_nonneg (sub_nonneg.mpr s.le),norm_of_nonneg (by positivity : 0 ≤ (1:ℝ)/(Y*log Y))]
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left h.1 (by norm_num : (0:ℝ) ≤ 51200))

end First

