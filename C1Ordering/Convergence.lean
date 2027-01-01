import ApproxAP
namespace First.Spectrum
open Filter Topology ReverseCover
noncomputable section

def H (b : ℕ) := liminf (rate (1/b) 1) atTop

theorem eventually_near {Y a b : ℕ} {d ε : ℝ} (y : 0 < Y) (pa : 0 < a) (pb : 0 < b)
    (c : a.Coprime b) (hd : 0 < d) (h : (b:ℝ)/Y < ε) :
    ∀ᶠ n in atTop, dist (rate ((a:ℝ)/b) d n) (approx Y b) < ε := by
  have t := tendsto_natCast_atTop_atTop.const_div_atTop ((a:ℝ)+1+numerator (modulus Y b) b)
  filter_upwards [eventually_gt_atTop (0:ℕ),t.eventually (gt_mem_nhds (sub_pos.mpr h))] with n p q
  exact (rate_error y pa pb c hd p).trans_lt (by linarith)

theorem exists_rate {a b : ℕ} {d : ℝ} (pa : 0 < a) (pb : 0 < b)
    (c : a.Coprime b) (hd : 0 < d) :
    ∃ L : ℝ, Tendsto (rate ((a:ℝ)/b) d) atTop (𝓝 L) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε he
  have u := tendsto_natCast_atTop_atTop.const_div_atTop (b:ℝ)
  obtain ⟨Y,hy,g⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (u.eventually (gt_mem_nhds (by linarith : 0 < ε/2)))).exists
  obtain ⟨N,e⟩ := eventually_atTop.mp (eventually_near hy pa pb c hd g)
  refine ⟨N,fun i hi j hj => ?_⟩
  exact (dist_triangle _ (approx Y b) _).trans_lt
    ((add_lt_add (e i hi) ((dist_comm _ _).trans_lt (e j hj))).trans_eq (add_halves ε))

theorem approx_error {a b : ℕ} {d L : ℝ} (pa : 0 < a) (pb : 0 < b) (c : a.Coprime b)
    (hd : 0 < d) (lim : Tendsto (rate ((a:ℝ)/b) d) atTop (𝓝 L)) {Y : ℕ} (y : 0 < Y) :
    dist L (approx Y b) ≤ (b:ℝ)/Y := by
  have t := tendsto_natCast_atTop_atTop.const_div_atTop ((a:ℝ)+1+numerator (modulus Y b) b)
  have q := t.const_add ((b:ℝ)/Y)
  rw [add_zero] at q
  exact le_of_tendsto_of_tendsto (lim.dist tendsto_const_nhds) q
    ((eventually_gt_atTop (0:ℕ)).mono fun _ p => rate_error y pa pb c hd p)

theorem approx_limit {a b : ℕ} {d L : ℝ} (pa : 0 < a) (pb : 0 < b) (c : a.Coprime b)
    (hd : 0 < d) (lim : Tendsto (rate ((a:ℝ)/b) d) atTop (𝓝 L)) :
    Tendsto (fun Y => approx Y b) atTop (𝓝 L) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have u := tendsto_natCast_atTop_atTop.const_div_atTop (b:ℝ)
  filter_upwards [eventually_gt_atTop (0:ℕ),u.eventually (gt_mem_nhds he)] with Y y e
  rw [dist_comm]
  exact (approx_error pa pb c hd lim y).trans_lt e

theorem canonical {b : ℕ} (p : 0 < b) :
    Tendsto (fun Y => approx Y b) atTop (𝓝 (H b)) ∧
      ∀ Y : ℕ, 0 < Y → |H b - approx Y b| ≤ (b:ℝ)/Y := by
  obtain ⟨L,h⟩ := exists_rate Nat.zero_lt_one p (Nat.coprime_one_left _) (by norm_num : (0:ℝ)<1)
  have e : H b = L := by simpa [H] using h.liminf_eq
  rw [e]
  refine ⟨approx_limit Nat.zero_lt_one p (Nat.coprime_one_left _) zero_lt_one h,?_⟩
  intro Y y
  rw [← Real.dist_eq]
  exact approx_error Nat.zero_lt_one p (Nat.coprime_one_left _) zero_lt_one h y

theorem rational_limit {a b : ℕ} {d : ℝ} (pa : 0 < a) (pb : 0 < b)
    (co : a.Coprime b) (hd : 0 < d) :
    Tendsto (rate ((a:ℝ)/b) d) atTop (𝓝 (H b)) := by
  obtain ⟨L,lim⟩ := exists_rate pa pb co hd
  have e := tendsto_nhds_unique (canonical pb).1 (approx_limit pa pb co hd lim)
  rwa [e]

theorem original_limit {v d : ℝ} (hv : 0 < v) (hd : 0 < d) :
    ∃ L : ℝ, Tendsto (Source.ratio v d) atTop (𝓝 L) := by
  rw [Source.ratio_eq hd]
  have p := div_pos hv hd
  by_cases ir : ∀ r : ℚ, v/d ≠ r
  · exact ⟨_,half p hd ir⟩
  push Not at ir
  obtain ⟨r,e⟩ := ir
  rw [e] at p ⊢
  have u := Rat.num_pos.mpr (Rat.cast_pos.mp p)
  have eq : (r:ℝ) = (r.num.natAbs:ℝ)/r.den := by
    rw [Rat.cast_def,← Int.cast_natCast (R := ℝ) r.num.natAbs,Int.natAbs_of_nonneg u.le]
  rw [eq]
  exact ⟨_,rational_limit (Int.natAbs_pos.mpr u.ne') r.den_pos r.reduced hd⟩

end
end First.Spectrum

