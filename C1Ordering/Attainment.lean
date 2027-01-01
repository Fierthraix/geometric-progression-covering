import Original

namespace First
open Finset Filter Topology ReverseCover
noncomputable section

theorem rational_lower {L d : ℝ} (lim : Tendsto core atTop (𝓝 L)) (hd : 0 < d)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (co : a.Coprime b) :
    L/2 ≤ liminf (rate ((a:ℝ)/b) d) atTop := by
  have h : Tendsto (fun Y : ℕ => (L - ((b:ℝ)+1)/Y)/2) atTop (𝓝 (L/2)) := by
    simpa only [sub_zero] using
      ((tendsto_natCast_atTop_atTop.const_div_atTop ((b:ℝ)+1)).const_sub L).div_const 2
  apply le_of_tendsto h
  filter_upwards [eventually_gt_atTop (0:ℕ)] with Y hy
  have t : Tendsto (fun n : ℕ => (core n - ((b:ℝ)+1)/Y - (overhead Y a b:ℝ)/n)/2)
      atTop (𝓝 ((L - ((b:ℝ)+1)/Y)/2)) := by
    simpa only [sub_zero] using ((lim.sub_const (((b:ℝ)+1)/Y)).sub
      (tendsto_natCast_atTop_atTop.const_div_atTop (overhead Y a b:ℝ))).div_const 2
  rw [← t.liminf_eq]
  exact liminf_le_liminf ((eventually_gt_atTop (0:ℕ)).mono fun _ hn =>
    cost_compare ha hb co hd hy hn) t.isBoundedUnder_ge
    (ratio_bound (by positivity) hd).isCoboundedUnder_ge

theorem least {L : ℝ} (lim : Tendsto core atTop (𝓝 L)) : IsLeast Rates (L/2) := by
  refine ⟨⟨1,1,zero_lt_one,zero_lt_one,(interval_limit lim).liminf_eq⟩,?_⟩
  rintro _ ⟨x,d,hx,hd,rfl⟩
  by_cases h : ∀ r : ℚ, x ≠ r
  · rw [(half hx hd h).liminf_eq]
    have u : L ≤ 1 := by
      apply le_of_tendsto lim
      filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      apply (div_le_one (by exact_mod_cast hn : (0:ℝ)<n)).mpr
      exact_mod_cast (trivialF (Icc 1 n)).trans (by simp [Nat.card_Icc] : (Icc 1 n).card ≤ n)
    linarith
  · push Not at h
    obtain ⟨r,rfl⟩ := h
    have p := Rat.num_pos.mpr (Rat.cast_pos.mp hx)
    have eq : (r:ℝ) = (r.num.natAbs:ℝ)/r.den := by
      rw [Rat.cast_def,← Int.cast_natCast (R := ℝ) r.num.natAbs,Int.natAbs_of_nonneg p.le]
    rw [eq]
    exact rational_lower lim hd (Int.natAbs_pos.mpr p.ne') r.den_pos r.reduced

/-- The first asymptotic constant of Sanna is attained by the positive integers.
The normalized interval costs have a genuine limit. -/
theorem attained : IsLeast Rates C₁ ∧ Tendsto (rate 1 1) atTop (𝓝 C₁) := by
  obtain ⟨L,lim⟩ := core_converges
  have e : C₁ = L/2 := (least lim).csInf_eq
  rw [e]
  exact ⟨least lim,interval_limit lim⟩

theorem finite_estimate (Y : ℕ) (hy : 0 < Y) :
    |C₁ - slope (modulus Y 1)/2| ≤ 1/(2*(Y:ℝ)) := by
  obtain ⟨L,lim⟩ := core_converges
  have e : C₁ = L/2 := (least lim).csInf_eq
  have h := core_bound lim hy
  rw [Real.dist_eq] at h
  rw [e,← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

end
end First
