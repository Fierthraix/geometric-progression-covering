import Cut
namespace First.Tiles
open Finset First.Compact Real ReverseCover
noncomputable section

theorem cut_weight {Y : ℕ} (y : 6 ≤ Y) :
    1-2/(Y:ℚ)^2 ≤ alpha Y * recip (cut Y).divisors := by
  let M := modulus Y 1
  have p : (6:ℚ) ≤ Y := by exact_mod_cast y
  have z : 0 < Y := by omega
  have d : Down M.divisors := fun _ h _ dv =>
    Nat.mem_divisors.mpr ⟨dv.trans (Nat.mem_divisors.mp h).1,(modpos Y 1).ne'⟩
  have v : rho (overflow Y) * recip M.divisors ≤ recip (cut Y).divisors :=
    (clean_many d (fun i hi => (pow_pos z 3).trans_le (overflow_big y hi))).trans
      (sum_le_sum_of_subset_of_nonneg (includes Y) (fun _ _ _ => by positivity))
  have f : 0 ≤ 1-1/(Y:ℚ)^2 := by
    rw [sub_nonneg,div_le_iff₀ (by positivity)]
    nlinarith
  have h : (Y:ℚ)/4^Y ≤ 1/(Y:ℚ)^2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have u : (Y:ℚ)^3 ≤ 4^Y := by exact_mod_cast cube_bound (by omega : 2 ≤ Y)
    linarith
  have g : 1-1/(Y:ℚ)^2 ≤ alpha Y * recip M.divisors :=
    (sub_le_sub le_rfl h).trans (density_near Y)
  have u := mul_le_mul (overflow_rho y) g f (f.trans (overflow_rho y))
  have w := mul_le_mul_of_nonneg_left v (alpha_pos Y).le
  rw [show 2/(Y:ℚ)^2 = 2*(1/(Y:ℚ)^2) by ring]
  linarith [sq_nonneg (1/(Y:ℚ)^2)]

theorem cut_close {Y : ℕ} (y : 6 ≤ Y) :
    price (cut Y).divisors ≤ approxC Y + 1/(Y:ℚ)^2 := by
  let M := modulus Y 1
  let D := (cut Y).divisors
  have m : D ⊆ M.divisors := fun x hx =>
    Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hx).1.trans (cut_dvd y),(modpos Y 1).ne'⟩
  have c : mass D ≤ mass M.divisors := by
    rw [prefix_sub m,full_price (modpos Y 1)]
    exact prefix_order (modpos Y 1) (by simp) fun _ => Nat.cast_le.mpr (mono inter_subset_right)
  have g : 0 ≤ price D := by
    have h : (34:ℚ)/100 ≤ price D := price_lower (divisor_tile (cut_pos Y))
    linarith
  have r : price D ≤ 1/2 := divisor_price_le (cut_pos Y)
  have v : 1-2/(Y:ℚ)^2 ≤ alpha Y*recip D := cut_weight y
  have w : alpha Y*recip D * price D = alpha Y/2 * mass D := by
    have p : 0 < recip D := recip_pos (divisor_tile (cut_pos Y))
    rw [price]
    field_simp
  have h := mul_le_mul_of_nonneg_right v g
  rw [w] at h
  rw [approx_mass]
  change price D ≤ alpha Y/2 * mass M.divisors + 1/(Y:ℚ)^2
  have e : 2/(Y:ℚ)^2 = 2*(1/(Y:ℚ)^2) := by ring
  rw [e] at h
  linarith [mul_le_mul_of_nonneg_left r (show 0 ≤ 1/(Y:ℚ)^2 by positivity),
    mul_le_mul_of_nonneg_left c (alpha_pos Y).le]

theorem cut_error {Y : ℕ} (y : 6 ≤ Y) :
    (price (cut Y).divisors:ℝ) - sInf Source.values ≤ (log 4 + 1)/(Y*log Y) := by
  have p : (1:ℝ) < Y := by exact_mod_cast (show 1 < Y by omega)
  have l := log_pos p
  have b : 1/(Y:ℝ)^2 ≤ 1/(Y*log Y) := by
    apply one_div_le_one_div_of_le (by positivity)
    rw [sq]
    exact mul_le_mul_of_nonneg_left ((log_le_sub_one_of_pos (by linarith : (0:ℝ)<Y)).trans
      (sub_le_self _ zero_le_one)) (Nat.cast_nonneg _)
  have h := (Rat.cast_le (K:=ℝ)).mpr (cut_close y)
  simp only [Rat.cast_add,Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,Rat.cast_one] at h
  rw [Source.all_values,add_div]
  change _ - C₁ ≤ _
  linarith [log_lower (show 1 < Y by omega)]

end
end First.Tiles
