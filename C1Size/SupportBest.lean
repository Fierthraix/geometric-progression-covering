import SupportScales
namespace First.Tiles
open Finset Filter Topology Real Asymptotics
noncomputable section

def boundedPrices (k : ℕ) : Set ℝ :=
  {x | ∃ S P : Targets, Tile S ∧ Carries P S ∧ P.card ≤ k ∧ x = (price S:ℝ)}

def bestK (k : ℕ) := sInf (boundedPrices k)

theorem trial_bounded {Y k : ℕ} (h : Y.primesLE.card ≤ k) : (trial Y:ℝ) ∈ boundedPrices k :=
  ⟨_,Y.primesLE,(factorial_tile Y).1,fun x hx p pr d =>
    Nat.mem_primesLE.mpr ⟨(factorial_tile Y).2 x hx p pr d,pr⟩,h,rfl⟩

theorem nonempty (k : ℕ) : (boundedPrices k).Nonempty :=
  ⟨_,trial_bounded (Y:=0) (by simp)⟩

theorem price_bound (k : ℕ) : sInf Source.values ∈ lowerBounds (boundedPrices k) := by
  rintro _ ⟨S,_,t,_,_,rfl⟩
  exact (strict t).le

theorem support_low : ∀ᶠ k : ℕ in atTop, 1/(240000000*(k:ℝ)*(log k)^2) ≤
    bestK k - sInf Source.values := by
  filter_upwards [eventually_ge_atTop (2:ℕ),large_spec,large_band,log_large] with k hk s m l
  obtain ⟨i,_,u,_⟩ := s
  have p : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have z : 0 < log (k:ℝ) := by linarith
  have y : 0 < large k := by omega
  rw [le_sub_iff_add_le,bestK]
  apply le_csInf (nonempty k)
  rintro _ ⟨S,P,t,sup,n,rfl⟩
  rw [← le_sub_iff_add_le]
  apply le_trans _ (band_gap y m t sup n)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have b := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) (large k)) u 2
  nlinarith [sq_nonneg ((k:ℝ)*log k)]

theorem trial_high {Y : ℕ} (hy : 1 < Y) :
    (trial Y:ℝ) - sInf Source.values ≤ 2*log 4/(Y*log Y) := by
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
  exact (trial_error hy).2.trans ((add_le_add le_rfl b).trans_eq (by ring))

theorem support_high : ∀ᶠ k : ℕ in atTop,
    bestK k - sInf Source.values ≤ 16*log 4/((k:ℝ)*(log k)^2) := by
  filter_upwards [eventually_ge_atTop (2:ℕ),short_spec,short_count,log_large] with k hk s m l
  obtain ⟨i,b,_⟩ := s
  have u : bestK k ≤ (trial (short k):ℝ) := csInf_le ⟨_,price_bound k⟩ (trial_bounded m)
  have z : 0 < log (k:ℝ) := by linarith
  have p : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have a := log_le_log p (show (k:ℝ) ≤ short k by exact_mod_cast i)
  have c : 0 < short k := by omega
  have d : 0 < log (short k) := z.trans_le a
  refine ((sub_le_sub u le_rfl).trans (trial_high (show 1 < short k by omega))).trans ?_
  have v := mul_le_mul b a z.le (Nat.cast_nonneg (α:=ℝ) (short k))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_le_mul_of_nonneg_left v (log_nonneg (by norm_num : (1:ℝ) ≤ 4))]

theorem support_theta :
    (fun k : ℕ => bestK k - sInf Source.values) =Θ[atTop]
      (fun k : ℕ => (1:ℝ)/(k*(log k)^2)) := by
  refine ⟨isBigO_iff.mpr ⟨16*log 4,?_⟩,isBigO_iff.mpr ⟨240000000,?_⟩⟩
  · filter_upwards [support_low,support_high] with k b h
    have a := (show (0:ℝ) ≤ 1/(240000000*k*(log k)^2) by positivity).trans b
    change ‖bestK k - sInf Source.values‖ ≤ 16*log 4 * ‖(1:ℝ)/(k*(log k)^2)‖
    rw [norm_of_nonneg a,norm_of_nonneg (by positivity : 0 ≤ (1:ℝ)/(k*(log k)^2))]
    exact h.trans_eq (by ring)
  · filter_upwards [support_low] with k b
    have a := (show (0:ℝ) ≤ 1/(240000000*k*(log k)^2) by positivity).trans b
    change ‖(1:ℝ)/(k*(log k)^2)‖ ≤ 240000000 * ‖bestK k - sInf Source.values‖
    rw [norm_of_nonneg a,norm_of_nonneg (by positivity : 0 ≤ (1:ℝ)/(k*(log k)^2))]
    exact le_trans (le_of_eq (by ring : (1:ℝ)/(k*(log k)^2) =
      240000000*(1/(240000000*k*(log k)^2)))) (mul_le_mul_of_nonneg_left b (by norm_num))

end
end First.Tiles

