import Combine
namespace First.Pairs
open Finset Filter Topology ReverseCover

theorem slope_value (Y : ℕ) : slope (modulus Y 1) = 2*(approxC Y:ℝ) := by
  unfold approxC slope sample
  dsimp only
  rw [numerator_eq (modpos Y 1)]
  push_cast
  ring

theorem eventually_ready {Y : ℕ} (sparse : 100*(band Y).card ≤ Y)
    (high : 34/100 < (approxC Y:ℝ)) : ∀ᶠ n in atTop, Ready Y n := by
  have h : 68/100 < slope (modulus Y 1) := by rw [slope_value]; linarith
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((sample_limit (modpos Y 1)).eventually_const_le h)
  filter_upwards [eventually_ge_atTop ((N+1)*(4*Y)^2)] with n hn
  refine ⟨sparse,?_⟩
  intro d hd le
  have t : N+1 ≤ n/d := (Nat.le_div_iff_mul_le hd).mpr ((Nat.mul_le_mul_left _ le).trans hn)
  have b : (0:ℝ) < ↑(n/d) := by exact_mod_cast (by omega : 0 < n/d)
  have c := hN (n/d) (by omega)
  unfold sample at c
  field_simp at c
  exact_mod_cast (show 68*(↑(n/d):ℝ) ≤ 100*(model (modulus Y 1) (n/d):ℝ) by linarith)

theorem cap_quadratic {Y : ℕ} (hy : 2 ≤ Y) (k : ℕ) :
    (smallLoss Y 1 ((4*Y)^2*k)).card ≤ 16*k := by
  let n := (4*Y)^2*k
  have h := cap_bound Y 1 n
  rw [pow_mul,show (2:ℕ)^2 = 4 by decide] at h
  have u := (Nat.mul_le_mul_left _ (cube_bound hy)).trans h
  apply Nat.le_of_mul_le_mul_left (c:=Y^3) _ (by positivity)
  rw [mul_comm (Y^3)]
  exact u.trans_eq (by unfold n; ring)

theorem scaled_saving {Y k : ℕ} (hy : 2 ≤ Y) (g : Ready Y ((4*Y)^2*k)) :
    200*F (Icc 1 ((4*Y)^2*k)) + (band Y).card*k ≤
      200*model (modulus Y 1) ((4*Y)^2*k) + 9601*k := by
  have f := finite_saving (by omega : 0 < Y) g
  have a : (4*Y)^2*k/Y^2 = 16*k := by
    rw [show (4*Y)^2*k = Y^2*(16*k) by ring,Nat.mul_div_cancel_left _ (by positivity)]
  rw [a,Nat.mul_div_cancel_left _ (by positivity)] at f
  have := cap_quadratic hy k
  omega

/-- A finite band estimate for the signed approximation error. -/
theorem signed_lower {Y : ℕ} (hy : 2 ≤ Y) (sparse : 100*(band Y).card ≤ Y)
    (high : 34/100 < (approxC Y:ℝ)) :
    ((band Y).card:ℝ) - 9601 ≤ 6400*(Y:ℝ)^2*((approxC Y:ℝ) - C₁) := by
  obtain ⟨L,lim⟩ := core_converges
  have e : C₁ = L/2 := (least lim).csInf_eq
  let M := modulus Y 1
  let t := fun k : ℕ => (4*Y)^2*k
  have tt : Tendsto t atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_left k (by positivity : 0 < (4*Y)^2)) tendsto_id
  have u : ((band Y).card:ℝ)-9601 ≤ 3200*(Y:ℝ)^2*(slope M - L) := by
    apply ge_of_tendsto ((((sample_limit (modpos Y 1)).sub lim).comp tt).const_mul _)
    filter_upwards [tt.eventually (eventually_ready sparse high),eventually_gt_atTop (0:ℕ)] with k g hk
    have b : 200*(F (Icc 1 (t k)):ℝ) + ((band Y).card:ℝ)*k ≤
        200*(model M (t k):ℝ) + 9601*k := by exact_mod_cast scaled_saving hy g
    change ((band Y).card:ℝ)-9601 ≤ 3200*(Y:ℝ)^2*
      ((model M (t k):ℝ)/↑(t k) - (F (Icc 1 (t k)):ℝ)/↑(t k))
    have r : (↑(t k):ℝ) = (4*(Y:ℝ))^2*k := by unfold t; push_cast; rfl
    rw [r]
    field_simp
    linarith
  unfold M at u
  rw [slope_value] at u
  rw [e]
  linarith

end First.Pairs

