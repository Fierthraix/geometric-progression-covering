import TileLimit
namespace First.Tiles
open Finset First.Compact Filter Topology ReverseCover Real Asymptotics
noncomputable section

def restricted (Y : ℕ) : Set ℝ := {x | ∃ S : Targets, Tile S ∧ Smooth S Y ∧ x = (price S:ℝ)}
def optimum (Y : ℕ) := sInf (restricted Y)

theorem trial_mem (Y : ℕ) : (trial Y:ℝ) ∈ restricted Y :=
  ⟨_,(factorial_tile Y).1,(factorial_tile Y).2,rfl⟩

theorem from_above {Y Z : ℕ} (yz : Y ≤ Z) :
    (approxC Z:ℝ) ≤ optimum Y := by
  apply le_csInf ⟨_,trial_mem Y⟩
  rintro _ ⟨S,t,s,rfl⟩
  exact_mod_cast dominates t (show Smooth S Z from fun x hx p pr d => (s x hx p pr d).trans yz)

theorem near (Y : ℕ) :
    (approxC Y:ℝ) ≤ optimum Y ∧ optimum Y ≤ (approxC Y:ℝ) + (Y:ℝ)/(2*4^Y) := by
  have b : BddBelow (restricted Y) := by
    refine ⟨sInf Source.values,?_⟩
    rintro _ ⟨S,t,_,rfl⟩
    exact (strict t).le
  exact ⟨from_above le_rfl,(csInf_le b (trial_mem Y)).trans (trial_close Y)⟩

theorem separated (Y : ℕ) : sInf Source.values < optimum Y := by
  obtain ⟨Z,e,h⟩ := (sharp_source.1.and (eventually_ge_atTop Y)).exists
  exact e.trans_le (from_above h)

theorem optimal_rate : ∀ᶠ Y : ℕ in atTop,
    1/(51200*(Y:ℝ)*log Y) ≤ optimum Y - sInf Source.values ∧
    optimum Y - sInf Source.values ≤ log 4/(Y*log Y) + Y/(2*4^Y) := by
  filter_upwards [signed_rate] with Y h
  rw [Source.all_values]
  change _ ≤ optimum Y - C₁ ∧ optimum Y - C₁ ≤ _
  constructor <;> linarith [(near Y).1,(near Y).2,h.1,h.2]

theorem optimal_theta :
    (fun Y : ℕ => optimum Y - sInf Source.values) =Θ[atTop]
      (fun Y : ℕ => (1:ℝ)/(Y*log Y)) := by
  refine ⟨isBigO_iff.mpr ⟨2*log 4,?_⟩,isBigO_iff.mpr ⟨51200,?_⟩⟩
  · filter_upwards [optimal_rate,eventually_gt_atTop (1:ℕ)] with Y h hy
    have y : (1:ℝ) < Y := by exact_mod_cast hy
    have l := log_pos y
    have w : (Y:ℝ)^3 ≤ 4^Y := by exact_mod_cast cube_bound hy
    have c : 1 ≤ 2*log 4 := by
      have e := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<4)
      linarith
    have b : (Y:ℝ)/(2*4^Y) ≤ log 4/(Y*log Y) := by
      field_simp
      linarith [mul_le_mul_of_nonneg_right c (by positivity : (0:ℝ) ≤ 4^Y),
        mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by linarith : (0:ℝ)<Y)) (sq_nonneg (Y:ℝ)),
        sq_nonneg (Y:ℝ)]
    change ‖optimum Y - sInf Source.values‖ ≤ 2*log 4 * ‖(1:ℝ)/(Y*log Y)‖
    rw [norm_of_nonneg (sub_nonneg.mpr (separated Y).le),norm_of_nonneg (by positivity : 0 ≤ (1:ℝ)/(Y*log Y))]
    exact h.2.trans ((add_le_add le_rfl b).trans_eq (by ring))
  · filter_upwards [optimal_rate,eventually_gt_atTop (1:ℕ)] with Y h hy
    have y : (1:ℝ) < Y := by exact_mod_cast hy
    have l := log_pos y
    change ‖(1:ℝ)/(Y*log Y)‖ ≤ 51200 * ‖optimum Y - sInf Source.values‖
    rw [norm_of_nonneg (sub_nonneg.mpr (separated Y).le),norm_of_nonneg (by positivity : 0 ≤ (1:ℝ)/(Y*log Y))]
    exact le_trans (le_of_eq (by ring : (1:ℝ)/(Y*log Y) = 51200*(1/(51200*Y*log Y))))
      (mul_le_mul_of_nonneg_left h.1 (by norm_num))

end
end First.Tiles

