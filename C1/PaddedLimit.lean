import PaddedCover

namespace Padded
open Filter Topology
noncomputable section

theorem estimate (r : Bool) (k m n : ℕ) (hk : m+2 ≤ k) :
    dist (rate r k n) (ReverseCover.rate 1 1 n) ≤ 1/(2:ℝ)^m := by
  by_cases z : n = 0
  · simp [rate,ReverseCover.rate,z]
  have pn : (0:ℝ) < n := by positivity
  have pm : (0:ℝ) < 2^m := by positivity
  have a : (ReverseCover.count 1 1 n:ℝ) ≤ cost r k n := by
    exact_mod_cast lower r (by omega : 0 < k) n
  have b : (cost r k n:ℝ) ≤ (ReverseCover.count 1 1 n:ℝ) + (IntegralGP.bad m n).card := by
    exact_mod_cast upper r k m n hk
  unfold rate ReverseCover.rate
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (div_le_div_of_nonneg_right a pn.le))]
  field_simp
  linarith [mul_le_mul_of_nonneg_right b pm.le, IntegralGP.bad_bound m n]

/-- The convergence as the permitted block length grows is uniform in N. -/
theorem uniform (r : Bool) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ k in atTop, ∀ n, dist (rate r k n) (ReverseCover.rate 1 1 n) < ε := by
  have a := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).const_div_atTop 1
  obtain ⟨m,h⟩ := (a.eventually (gt_mem_nhds he)).exists
  filter_upwards [eventually_ge_atTop (m+2)] with k hk n
  exact lt_of_le_of_lt (estimate r k m n hk) h

/-- This implication isolates the remaining interval-limit hypothesis. -/
theorem joint_of_interval (r : Bool) {L : ℝ}
    (h : Tendsto (ReverseCover.rate 1 1) atTop (𝓝 L)) :
    Tendsto (fun x : ℕ × ℕ => rate r x.1 x.2) (atTop ×ˢ atTop) (𝓝 L) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  refine eventually_prod_iff.mpr ⟨_,uniform r _ (half_pos he),_,
    Metric.tendsto_nhds.mp h _ (half_pos he),?_⟩
  intro k hk n hn
  change dist (rate r k n) _ < ε
  exact lt_of_le_of_lt (dist_triangle _ (ReverseCover.rate 1 1 n) _)
    ((add_lt_add (hk n) hn).trans_eq (add_halves _))

end
end Padded
