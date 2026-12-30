import Period
namespace First
open Finset Filter Topology
noncomputable section

def core (n : ℕ) : ℝ := (F (Icc 1 n):ℝ)/n
def sample (M n : ℕ) : ℝ := (model M n:ℝ)/n
def slope (M : ℕ) : ℝ := sample M (M*M)

theorem sample_error {M n : ℕ} (hm : 0 < M) (hn : 0 < n) :
    dist (sample M n) (slope M) ≤ (model M (M*M):ℝ)/n := by
  let P := M*M
  have pp : 0 < P := Nat.mul_pos hm hm
  let k := n/P
  have lt : k*P ≤ n := Nat.div_mul_le_self _ _
  have gt : n ≤ (k+1)*P := by rw [mul_comm]; exact (Nat.lt_mul_div_succ n pp).le
  have l : (k:ℝ)*model M P ≤ model M n := by
    exact_mod_cast ((dilation M k hm).ge.trans (model_mono M lt))
  have u : (model M n:ℝ) ≤ ((k:ℝ)+1)*model M P := by
    exact_mod_cast ((model_mono M gt).trans (dilation M (k+1) hm).le)
  have a : (k:ℝ)*P ≤ n := by exact_mod_cast lt
  have b : (n:ℝ) ≤ ((k:ℝ)+1)*P := by exact_mod_cast gt
  have h : (0:ℝ) < P := by exact_mod_cast pp
  have q : (0:ℝ) < n := by exact_mod_cast hn
  have r : (0:ℝ) ≤ model M P := Nat.cast_nonneg _
  rw [Real.dist_eq,abs_le]
  change -((model M P:ℝ)/n) ≤ (model M n:ℝ)/n-(model M P:ℝ)/P ∧
    (model M n:ℝ)/n-(model M P:ℝ)/P ≤ (model M P:ℝ)/n
  constructor
  · field_simp
    linarith [mul_le_mul_of_nonneg_right l h.le,mul_le_mul_of_nonneg_left b r]
  · field_simp
    linarith [mul_le_mul_of_nonneg_right u h.le,mul_le_mul_of_nonneg_left a r]

theorem sample_limit {M : ℕ} (hm : 0 < M) : Tendsto (sample M) atTop (𝓝 (slope M)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have t := tendsto_natCast_atTop_atTop.const_div_atTop (model M (M*M):ℝ)
  filter_upwards [eventually_gt_atTop (0:ℕ),t.eventually (gt_mem_nhds he)] with n hn h
  exact (sample_error hm hn).trans_lt h

theorem core_error {Y n : ℕ} (hy : 0 < Y) (hn : 0 < n) :
    dist (core n) (sample (modulus Y 1) n) ≤ 1/(Y:ℝ) := by
  let m := modulus Y 1
  have u : (F (Icc 1 n):ℝ)*Y ≤ model m n* (Y:ℝ)+n := by
    exact_mod_cast (show F (Icc 1 n)*Y ≤ model m n*Y+n by
      have g := Nat.mul_le_mul_right Y (model_upper Y n)
      rw [add_mul] at g
      exact g.trans (Nat.add_le_add_left (small_bound Y 1 n) _))
  have v : (model m n:ℝ)*Y ≤ F (Icc 1 n)*(Y:ℝ)+n := by
    exact_mod_cast (show model m n*Y ≤ F (Icc 1 n)*Y+n by
      have g := Nat.mul_le_mul_right Y (model_lower hy n)
      rw [add_mul] at g
      exact g.trans (Nat.add_le_add_left (large_bound Y n hy) _))
  have h : (0:ℝ) < Y := by exact_mod_cast hy
  have q : (0:ℝ) < n := by exact_mod_cast hn
  rw [Real.dist_eq,abs_le]
  unfold core sample
  constructor <;> field_simp <;> linarith

theorem core_converges : ∃ L, Tendsto core atTop (𝓝 L) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε he
  have h : 0 < ε/4 := by linarith
  have u := tendsto_natCast_atTop_atTop.const_div_atTop (1:ℝ)
  obtain ⟨Y,hy,g⟩ := ((eventually_gt_atTop (0:ℕ)).and (u.eventually (gt_mem_nhds h))).exists
  let M := modulus Y 1
  have v : ∀ᶠ n in atTop, dist (core n) (slope M) < ε/2 := by
    filter_upwards [eventually_gt_atTop (0:ℕ),
      Metric.tendsto_nhds.mp (sample_limit (modpos Y 1)) _ h] with n hn hn'
    exact (dist_triangle _ (sample M n) _).trans_lt
      ((add_lt_add ((core_error hy hn).trans_lt g) hn').trans_eq (by ring))
  obtain ⟨N,e⟩ := eventually_atTop.mp v
  refine ⟨N,fun a ha b hb => ?_⟩
  exact (dist_triangle _ (slope M) _).trans_lt
    ((add_lt_add (e a ha) ((dist_comm _ _).trans_lt (e b hb))).trans_eq (add_halves ε))

theorem core_bound {L : ℝ} (lim : Tendsto core atTop (𝓝 L)) {Y : ℕ} (hy : 0 < Y) :
    dist L (slope (modulus Y 1)) ≤ 1/(Y:ℝ) := by
  apply le_of_tendsto (lim.dist (sample_limit (modpos Y 1)))
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact core_error hy hn

end
end First
