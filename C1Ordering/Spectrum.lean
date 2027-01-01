import BelowHalf
import Mathlib.NumberTheory.Real.Irrational

namespace First.Spectrum
open Filter Topology ReverseCover Real
noncomputable section

theorem gap {b : ℕ} (p : 1 < b) :
    max (3/8) ((1-1/(b:ℝ))/2) ≤ H b := by
  simpa only [H,Nat.cast_one,max_le_iff] using
    denominator_gap Nat.zero_lt_one p (Nat.coprime_one_left _) (by norm_num : (0:ℝ)<1)

theorem strict_half {b : ℕ} (p : 0 < b) : H b < 1/2 :=
  (below_half p).trans_lt (sub_lt_self _ (by positivity))

theorem large_denominator : Tendsto H atTop (𝓝 (1/2)) := by
  have t := ((tendsto_natCast_atTop_atTop.const_div_atTop (1:ℝ)).const_sub 1).div_const 2
  rw [sub_zero] at t
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' t tendsto_const_nhds
  · exact (eventually_gt_atTop 1).mono fun b hb => (le_max_right _ _).trans (gap hb)
  exact (eventually_gt_atTop 0).mono fun b hb => (strict_half hb).le

theorem first_value : H 1 = sInf Source.values := by
  have r := rational_limit Nat.zero_lt_one Nat.zero_lt_one (Nat.coprime_one_left _)
    (by norm_num : (0:ℝ)<1)
  rw [Nat.cast_one,div_one] at r
  rw [Source.all_values]
  exact tendsto_nhds_unique r attained.2

theorem rational_value {x d : ℝ} (hx : 0 < x) (hd : 0 < d) (h : ¬Irrational x) :
    ∃ b : ℕ, 0 < b ∧ Tendsto (rate x d) atTop (𝓝 (H b)) := by
  obtain ⟨r,e⟩ := of_not_not h
  rw [← e] at hx ⊢
  have u := Rat.num_pos.mpr (Rat.cast_pos.mp hx)
  have eq : (r:ℝ) = (r.num.natAbs:ℝ)/r.den := by
    rw [Rat.cast_def,← Int.cast_natCast (R := ℝ) r.num.natAbs,Int.natAbs_of_nonneg u.le]
  rw [eq]
  exact ⟨_,r.den_pos,rational_limit (Int.natAbs_pos.mpr u.ne') r.den_pos r.reduced hd⟩

theorem half_iff {v d : ℝ} (hv : 0 < v) (hd : 0 < d) :
    liminf (Source.ratio v d) atTop = 1/2 ↔ Irrational (v/d) := by
  rw [Source.ratio_eq hd]
  constructor
  · intro e
    by_contra h
    obtain ⟨b,p,g⟩ := rational_value (div_pos hv hd) hd h
    exact (strict_half p).ne (g.liminf_eq.symm.trans e)
  exact fun ir => (half (div_pos hv hd) hd ir.ne_rat).liminf_eq

def rationalValues := H '' (Set.Ici 1)

theorem spectrum : Source.values = insert (1/2) rationalValues := by
  rw [Source.all_values]
  ext x
  constructor
  · rintro ⟨u,d,hu,hd,rfl⟩
    by_cases ir : Irrational u
    · exact Set.mem_insert_iff.mpr (Or.inl (half hu hd ir.ne_rat).liminf_eq)
    obtain ⟨b,p,e⟩ := rational_value hu hd ir
    exact Set.mem_insert_iff.mpr (Or.inr ⟨b,p,e.liminf_eq.symm⟩)
  intro hx
  rcases Set.mem_insert_iff.mp hx with rfl|⟨b,h,rfl⟩
  · have p : 0 < √(2:ℝ) := by positivity
    exact ⟨_,1,p,one_pos,(half p one_pos irrational_sqrt_two.ne_rat).liminf_eq⟩
  have p : 0 < b := h
  exact ⟨1/b,1,by positivity,one_pos,rfl⟩

theorem infinite : rationalValues.Infinite := by
  intro h
  have e : (1:ℝ)/2 ∈ rationalValues := h.isClosed.mem_of_tendsto large_denominator
    ((eventually_gt_atTop (0:ℕ)).mono fun b hb => ⟨b,hb,rfl⟩)
  obtain ⟨b,p,w⟩ := e
  exact (strict_half p).ne w

theorem finite_below {r : ℝ} (h : r < 1/2) : (Source.values ∩ Set.Iic r).Finite := by
  obtain ⟨N,e⟩ := eventually_atTop.mp (large_denominator.eventually (lt_mem_nhds h))
  apply ((Set.finite_Icc 1 N).image H).subset
  rintro x ⟨m,g⟩
  rw [spectrum] at m
  have u : x ≤ r := g
  rcases Set.mem_insert_iff.mp m with rfl|⟨b,hb,rfl⟩
  · exact (h.not_ge u).elim
  exact ⟨b,⟨hb,le_of_not_ge (fun a => (e b a).not_ge u)⟩,rfl⟩

end
end First.Spectrum

