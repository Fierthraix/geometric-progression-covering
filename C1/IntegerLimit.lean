import IntegerCover

namespace IntegralGP
open Finset Filter Topology
noncomputable section

theorem finite_estimate (k m n : ℕ) (hk : 2*m+4 ≤ k) (hn : 0 < n) :
    1/2 - 1/(2:ℝ)^m ≤ rate k n ∧ rate k n ≤ 1/2 + 1/(2:ℝ)^m + 1/n := by
  have pn : (0:ℝ) < n := by exact_mod_cast hn
  have pm : (0:ℝ) < 2^m := by positivity
  constructor
  · have h : (n:ℝ) ≤ 2*(cost k n:ℝ)+2*((bad m n).card:ℝ) := by
      exact_mod_cast (show n ≤ 2*cost k n + 2*(bad m n).card by have := lower k m n hk; omega)
    have u := bad_bound m n
    unfold rate
    field_simp
    linarith [mul_le_mul_of_nonneg_right h pm.le]
  · have g := upper k n (by omega)
    have h : 2*(cost k n:ℝ) ≤ (n:ℝ)+1+2*((n/2^k:ℕ):ℝ) := by
      exact_mod_cast (show 2*cost k n ≤ n+1+2*(n/2^k) by omega)
    have u : ((n/2^k:ℕ):ℝ)*2^m ≤ n := by
      exact_mod_cast (Nat.mul_le_mul_left (n/2^k)
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : m ≤ k))).trans
          (Nat.div_mul_le_self n (2^k))
    unfold rate
    field_simp
    linarith [mul_le_mul_of_nonneg_right h pm.le]

theorem small (ε : ℝ) (he : 0 < ε) :
    ∃ K N : ℕ, ∀ k ≥ K, ∀ n ≥ N, 1/2 - ε ≤ rate k n ∧ rate k n ≤ 1/2 + ε := by
  have a := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).const_div_atTop 1
  have b := tendsto_natCast_atTop_atTop.const_div_atTop (1:ℝ)
  obtain ⟨m,h⟩ := (a.eventually (gt_mem_nhds (half_pos he))).exists
  obtain ⟨N,t⟩ := eventually_atTop.1 (b.eventually (gt_mem_nhds (half_pos he)))
  change 1/(2:ℝ)^m < ε/2 at h
  refine ⟨2*m+4,N+1,fun k hk n hn => ?_⟩
  have u : 1/(n:ℝ) < ε/2 := t n (by omega)
  obtain ⟨p,q⟩ := finite_estimate k m n hk (by omega)
  constructor <;> linarith

/-- Uniform joint limit without assuming a prior limit for any fixed k. -/
theorem joint : Tendsto (fun x : ℕ × ℕ => rate x.1 x.2) (atTop ×ˢ atTop) (𝓝 (1/2:ℝ)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨K,N,h⟩ := small (ε/2) (half_pos he)
  refine eventually_prod_iff.mpr ⟨_,eventually_ge_atTop K,_,eventually_ge_atTop N,?_⟩
  intro k hk n hn
  obtain ⟨a,b⟩ := h k hk n hn
  change dist (rate k n) _ < ε
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

theorem limits :
    Tendsto (fun k => liminf (rate k) atTop) atTop (𝓝 (1/2:ℝ)) ∧
    Tendsto (fun k => limsup (rate k) atTop) atTop (𝓝 (1/2:ℝ)) := by
  have u (ε : ℝ) (he : 0 < ε) :
      ∀ᶠ k in atTop, dist (liminf (rate k) atTop) (1/2) < ε ∧
        dist (limsup (rate k) atTop) (1/2) < ε := by
    obtain ⟨K,N,h⟩ := small (ε/2) (half_pos he)
    filter_upwards [eventually_ge_atTop K] with k hk
    have z := eventually_atTop.mpr ⟨N,h k hk⟩
    have a : IsBoundedUnder (· ≥ ·) atTop (rate k) := ⟨_,z.mono fun _ g => g.1⟩
    have b : IsBoundedUnder (· ≤ ·) atTop (rate k) := ⟨_,z.mono fun _ g => g.2⟩
    have l := le_liminf_of_le b.isCoboundedUnder_ge (z.mono fun _ g => g.1)
    have r := limsup_le_of_le a.isCoboundedUnder_le (z.mono fun _ g => g.2)
    have mid := liminf_le_limsup b a
    simp only [Real.dist_eq,abs_lt]
    constructor <;> constructor <;> linarith
  exact ⟨Metric.tendsto_nhds.mpr fun ε he => (u ε he).mono fun _ g => g.1,
    Metric.tendsto_nhds.mpr fun ε he => (u ε he).mono fun _ g => g.2⟩

end
end IntegralGP
