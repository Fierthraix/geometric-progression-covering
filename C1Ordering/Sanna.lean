import CoverNumber

/-! The second optimal asymptotic constant on page 2 of Sanna (2013). -/
namespace Progress
open Finset Filter Topology
noncomputable section
variable {u q : ℝ}

theorem triple_cover (hu : 0 < u) (hq : 1 < q) (eq : q^5-1 = 6*(q-1)) (n : ℕ) :
    number u q n ≤ (n+2)/3 + 1 := by
  classical
  let f := fun i : ℕ => (u*q^(3*i),u*q^(3*i)*(q-1))
  let extra := (u*q^2,(1:ℝ))
  let S := insert extra ((range ((n+2)/3)).image f)
  have a : 0 < q := zero_lt_one.trans hq
  have valid : Cover u q n S := by
    constructor
    · intro p hp
      rcases mem_insert.mp hp with rfl|h
      · exact ⟨(mul_pos hu (pow_pos a 2)).le,zero_lt_one⟩
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact ⟨(mul_pos hu (pow_pos a _)).le,mul_pos (mul_pos hu (pow_pos a _)) (sub_pos.mpr hq)⟩
    · intro j hj
      by_cases e : j = 2
      · exact ⟨extra,mem_insert_self ..,0,by simp [extra,e]⟩
      have g : ∃ i : ℕ, i < (n+2)/3 ∧ (j = 3*i ∨ j = 3*i+1 ∨ j = 3*i+5) := by
        by_cases k : j%3 = 2
        · exact ⟨j/3-1,by omega,by omega⟩
        · exact ⟨j/3,by omega,by omega⟩
      obtain ⟨i,hi,h⟩ := g
      refine ⟨f i,mem_insert_of_mem (mem_image_of_mem _ (mem_range.mpr hi)),?_⟩
      rcases h with rfl|rfl|rfl
      · exact ⟨0,by simp [f]⟩
      · refine ⟨1,?_⟩
        simp only [f,Nat.cast_one,pow_succ]
        ring
      · refine ⟨6,?_⟩
        simp only [f,Nat.cast_ofNat,pow_add]
        linear_combination -u*q^(3*i)*eq
  exact (upper valid).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right (card_image_le.trans (card_range _).le) 1))

def rate (u q : ℝ) (n : ℕ) : ℝ := number u q n / (n:ℝ)
def Rates : Set ℝ := {a | ∃ u q : ℝ, 0 < u ∧ 1 < q ∧ ¬ Radical q ∧ liminf (rate u q) atTop = a}

theorem rate_lower (hu : 0 < u) (hq : 1 < q) (irr : ¬ Radical q) :
    ∀ᶠ n in atTop, (1:ℝ)/3 ≤ rate u q n := by
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have h : (n:ℝ) ≤ 3*(number u q n:ℝ) := by exact_mod_cast lower hu hq irr n
  unfold rate
  exact (le_div_iff₀ (by exact_mod_cast hn : 0 < (n:ℝ))).mpr (by linarith)

theorem rate_limit (hu : 0 < u) (hq : 1 < q) (irr : ¬ Radical q) (eq : q^5-1 = 6*(q-1)) :
    Tendsto (rate u q) atTop (𝓝 ((1:ℝ)/3)) := by
  have t : Tendsto (fun n : ℕ => (1:ℝ)/3+2/n) atTop (𝓝 ((1:ℝ)/3)) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := (1:ℝ)/3)).add (tendsto_natCast_atTop_atTop.const_div_atTop 2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t (rate_lower hu hq irr)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have g := triple_cover hu hq eq n
  have b : 3*(number u q n:ℝ) ≤ n+5 := by
    exact_mod_cast (show 3*number u q n ≤ n+5 by omega)
  have p : 0 < (n:ℝ) := by exact_mod_cast hn
  unfold rate
  field_simp
  linarith

theorem exact_rate : IsLeast Rates ((1:ℝ)/3) := by
  constructor
  · obtain ⟨q,h,irr,e⟩ := attaining_ratio
    exact ⟨1,q,zero_lt_one,h,irr,(rate_limit zero_lt_one h irr e).liminf_eq⟩
  · rintro _ ⟨u,q,h,k,i,rfl⟩
    have bounded : IsBoundedUnder (· ≤ ·) atTop (rate u q) := by
      refine ⟨1,?_⟩
      change ∀ᶠ n in atTop, rate u q n ≤ 1
      filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      obtain ⟨S,g,e⟩ := trivial_cover h k n
      exact (div_le_one (by exact_mod_cast hn : 0 < (n:ℝ))).mpr (by exact_mod_cast (upper g).trans e)
    exact le_liminf_of_le bounded.isCoboundedUnder_ge (rate_lower h k i)

theorem C₂ : sInf Rates = (1:ℝ)/3 := exact_rate.csInf_eq

end
end Progress
