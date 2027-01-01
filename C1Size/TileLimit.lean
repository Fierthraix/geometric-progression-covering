import Domination
namespace First.Tiles
open Finset First.Compact Filter Topology ReverseCover
noncomputable section

def trial (Y : ℕ) : ℚ := price (modulus Y 1).divisors

theorem factor_price (Y : ℕ) :
    approxC Y = (alpha Y * recip (modulus Y 1).divisors)*trial Y := by
  have p := recip_pos (factorial_tile Y).1
  rw [approx_mass,trial,price]
  field_simp

theorem trial_close (Y : ℕ) : (trial Y : ℝ) ≤ (approxC Y:ℝ) + (Y:ℝ)/(2*4^Y) := by
  suffices trial Y ≤ approxC Y + (Y:ℚ)/(2*4^Y) by
    simpa only [Rat.cast_add,Rat.cast_div,Rat.cast_mul,Rat.cast_natCast,Rat.cast_pow,
      Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr this
  have l : 0 ≤ trial Y :=
    div_nonneg (mass_nonneg _) (mul_nonneg (by norm_num) (recip_pos (factorial_tile Y).1).le)
  have u : trial Y ≤ 1/2 := divisor_price_le (modpos Y 1)
  have z : (0:ℚ) ≤ (Y:ℚ)/4^Y := by positivity
  rw [factor_price,show (Y:ℚ)/(2*4^Y) = ((Y:ℚ)/4^Y)/2 by ring]
  linarith [mul_le_mul_of_nonneg_right (density_near Y) l,mul_le_mul_of_nonneg_left u z]

theorem trial_error {Y : ℕ} (hy : 1 < Y) :
    0 < (trial Y:ℝ) - sInf Source.values ∧
    (trial Y:ℝ) - sInf Source.values ≤ Real.log 4 / (Y * Real.log Y) + Y/(2*4^Y) := by
  refine ⟨sub_pos.mpr (strict (factorial_tile Y).1),?_⟩
  rw [Source.all_values]
  change (trial Y:ℝ) - C₁ ≤ _
  linarith [log_lower hy,trial_close Y]

theorem trial_limit : Tendsto (fun Y => (trial Y:ℝ)) atTop (𝓝 (sInf Source.values)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have t := tendsto_natCast_atTop_atTop.const_div_atTop (1:ℝ)
  filter_upwards [eventually_gt_atTop (1:ℕ),t.eventually (gt_mem_nhds he)] with Y hy e
  have p : (1:ℝ) < Y := by exact_mod_cast hy
  have w : (Y:ℝ)^3 ≤ 4^Y := by exact_mod_cast cube_bound hy
  have b : (Y:ℝ)/(2*4^Y) ≤ 1/(2*(Y:ℝ)) := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left p.le (sq_nonneg (Y:ℝ))]
  have m := (abs_le.mp (Source.evaluation.2.2.2 Y (by omega))).1
  have a := strict (factorial_tile Y).1
  change sInf Source.values < (trial Y:ℝ) at a
  rw [Real.dist_eq,abs_of_pos (sub_pos.mpr a)]
  apply lt_of_le_of_lt _ e
  change (trial Y:ℝ) - sInf Source.values ≤ 1 / (Y:ℝ)
  rw [show (1:ℝ)/(Y:ℝ) = 2*(1/(2*(Y:ℝ))) by ring]
  linarith [trial_close Y]

def prices : Set ℝ := {x | ∃ S : Targets, Tile S ∧ x = (price S:ℝ)}
def rectanglePrices : Set ℝ :=
  {x | ∃ K : ℕ, 0 < K ∧ x = (price K.divisors:ℝ)}

theorem no_equality : ∀ x ∈ prices, sInf Source.values < x := by
  rintro _ ⟨S,t,rfl⟩
  exact strict t

theorem glb {P : Set ℝ} (h : P ⊆ prices) (m : ∀ Y, (trial Y:ℝ) ∈ P) :
    IsGLB P (sInf Source.values) := by
  refine ⟨fun _ hx => (no_equality _ (h hx)).le,?_⟩
  intro x hx
  exact ge_of_tendsto trial_limit (Eventually.of_forall fun Y => hx (m Y))

theorem variational :
    sInf Source.values = sInf prices ∧ sInf Source.values = sInf rectanglePrices ∧
    sInf Source.values ∉ prices := by
  have e (Y : ℕ) : (trial Y:ℝ) ∈ rectanglePrices :=
    ⟨modulus Y 1,modpos Y 1,rfl⟩
  have sub : rectanglePrices ⊆ prices := by
    rintro _ ⟨K,h,rfl⟩
    exact ⟨K.divisors,divisor_tile h,rfl⟩
  exact ⟨((glb (Set.Subset.rfl : prices ⊆ prices) (fun Y => sub (e Y))).csInf_eq ⟨_,sub (e 1)⟩).symm,
    ((glb sub e).csInf_eq ⟨_,e 1⟩).symm,fun h => (no_equality _ h).false⟩

end
end First.Tiles
