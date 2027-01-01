import Positive
namespace First
open Finset Real Filter Topology ReverseCover

theorem split_factor {Y Z z : ℕ} (yz : Y ≤ Z) (zz : Z ≤ z) :
    (factorQ Y z:ℝ) = (factorQ Y Z:ℝ)*(factorQ Z z:ℝ) := by
  have e : between Y z = between Y Z ∪ between Z z := by
    ext p
    simp only [between,mem_union,mem_filter,mem_Ioc]
    grind
  have d : Disjoint (between Y Z) (between Z z) := by
    simp only [disjoint_left,between,mem_filter,mem_Ioc]
    grind
  rw [factor_formula,factor_formula,factor_formula,e,prod_union d]

theorem refined_lower {Y Z : ℕ} (hy : 0 < Y) (yz : Y ≤ Z) (hz : 1 < Z) :
    (approxC Y:ℝ)*(factorQ Y Z:ℝ)*(1-2*log 4/(Z*log Z)) ≤ C₁ := by
  let a := (approxC Y:ℝ)*(factorQ Y Z:ℝ)
  let low := a*(1-2*log 4/(Z*log Z))
  have h : Tendsto (fun z : ℕ => low-(1/2:ℝ)/z) atTop (𝓝 low) := by
    simpa using (tendsto_natCast_atTop_atTop.const_div_atTop ((1:ℝ)/2)).const_sub low
  apply le_of_tendsto h
  filter_upwards [eventually_ge_atTop Z] with z zz
  apply le_trans _ (product_lower (Y:=Y) (Z:=z) hy (by omega))
  rw [split_factor yz zz,← mul_assoc,div_div]
  apply sub_le_sub_right
  have ha : 0 ≤ a := by
    apply mul_nonneg (approx_bounds Y).1
    unfold factorQ
    positivity
  apply mul_le_mul_of_nonneg_left _ ha
  rw [factor_formula]
  exact (sub_le_sub_left (prime_tail hz zz) 1).trans
    (product_loss _ (fun p hp => (between_pr Z z p hp).1.pos))

theorem power_cutoff {Y : ℕ} (hy : 0 < Y) (yz : Y ≤ 256) :
    (approxC Y:ℝ)*(factorQ Y 256:ℝ)*(511/512) ≤ C₁ := by
  have h : (1:ℝ)-2*log 4/(↑(256:ℕ)*log (↑(256:ℕ))) = 511/512 := by
    have c : 0 < log 4 := log_pos (by norm_num)
    have l : log (↑(256:ℕ)) = 4*log 4 := by
      rw [show (↑(256:ℕ):ℝ) = 4^4 by norm_num,log_pow]
      norm_num
    rw [l]
    push_cast
    field_simp
    ring
  rw [← h]
  exact refined_lower hy yz (by decide)

set_option maxRecDepth 2048 in
theorem strong_lower : 341/1000 < C₁ := by
  apply lt_of_lt_of_le _ (power_cutoff (Y:=3) (by decide) (by decide))
  rw [Grid.check_three,factorQ]
  let U := ∏ p ∈ between 3 256, (p^2-1)
  let V := ∏ p ∈ between 3 256, p^2
  have hV : (0:ℝ) < V := by
    exact_mod_cast (prod_pos fun p hp => pow_pos (between_pr 3 256 p hp).1.pos 2 : 0 < V)
  have h : 341 * 2916 * 512 * V < 1093 * 511 * 1000 * U := by
    unfold U V
    decide +kernel
  have h' : 341 * 2916 * 512 * (V:ℝ) < 1093 * 511 * 1000 * (U:ℝ) := by exact_mod_cast h
  change (341:ℝ)/1000 < ((1093/2916:ℚ):ℝ) * (((U:ℚ)/(V:ℚ):ℚ):ℝ) * (511/512)
  rw [Rat.cast_div,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast]
  norm_num
  field_simp
  linarith

/-- Explicit bounds on the infimum in Sanna's formulation, including feasibility. -/
theorem source_enclosure :
    341/1000 < sInf Source.values ∧ sInf Source.values < 37/100 := by
  rw [Source.all_values]
  exact ⟨strong_lower,OddCover.upper.trans_lt (by norm_num)⟩

end First
