import ChebTail
namespace First
open Real Finset ReverseCover Filter Topology
noncomputable section

theorem approx_bounds (Y : ℕ) : 0 ≤ (approxC Y:ℝ) ∧ (approxC Y:ℝ) ≤ 1/2 := by
  let M := modulus Y 1
  have hm : 0 < M := modpos Y 1
  have u (n : ℕ) : model M n ≤ n := by
    rw [model_eq hm]
    refine (sum_le_sum fun i _ => trivialF (fibre (part M) i (represented M n))).trans ?_
    unfold fibre
    rw [sum_card_fiberwise_eq_card_filter]
    exact (card_filter_le _ _).trans ((card_filter_le _ _).trans (by simp [Nat.card_Icc]))
  have v : (model M (M*M):ℝ) ≤ (M:ℝ)*M := by exact_mod_cast u (M*M)
  change 0 ≤ (((numerator M:ℚ)/(2*(M*M)):ℚ):ℝ) ∧
    (((numerator M:ℚ)/(2*(M*M)):ℚ):ℝ) ≤ 1/2
  rw [numerator_eq hm]
  push_cast
  exact ⟨by positivity,by field_simp; linarith⟩

theorem product_loss (S : Targets) (h : ∀ p ∈ S, 0 < p) :
    1 - (∑ p ∈ S, 1/(p:ℝ)^2) ≤ ∏ p ∈ S, (1-1/(p:ℝ)^2) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S g ih =>
    have hp : (1:ℝ) ≤ p := by exact_mod_cast h p (mem_insert_self _ _)
    have a : 1/(p:ℝ)^2 ≤ 1 := by
      rw [div_le_iff₀ (by positivity : (0:ℝ) < (p:ℝ)^2)]
      nlinarith
    have u := ih (fun q hq => h q (mem_insert_of_mem hq))
    rw [sum_insert g,prod_insert g]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left u (sub_nonneg.mpr a))
    linarith [mul_nonneg (by positivity : 0 ≤ 1/(p:ℝ)^2)
      (sum_nonneg (s:=S) fun i _ => (by positivity : 0 ≤ 1/(i:ℝ)^2))]

theorem factor_formula (Y Z : ℕ) :
    (factorQ Y Z:ℝ) = ∏ p ∈ between Y Z, (1-1/(p:ℝ)^2) := by
  rw [factorQ,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast,Nat.cast_prod,Nat.cast_prod,← prod_div_distrib]
  apply prod_congr rfl
  intro p hp
  have h := (between_pr Y Z p hp).1.pos
  have ht : (0:ℝ) < p := by exact_mod_cast h
  rw [Nat.cast_sub (pow_pos h 2),Nat.cast_pow,Nat.cast_one,sub_div,div_self (by positivity)]

theorem log_lower {Y : ℕ} (hy : 1 < Y) :
    (approxC Y:ℝ) - log 4/(Y*log Y) ≤ C₁ := by
  let a := (approxC Y:ℝ)
  let E := log 4/(Y*log Y)
  have hY : (1:ℝ) < Y := by exact_mod_cast hy
  have hE : 0 ≤ E := div_nonneg (log_pos (by norm_num : (1:ℝ)<4)).le
    (mul_nonneg (by linarith) (log_pos hY).le)
  have h : Tendsto (fun z : ℕ => a-E-(1/2:ℝ)/z) atTop (𝓝 (a-E)) := by
    have t := (tendsto_natCast_atTop_atTop.const_div_atTop ((1:ℝ)/2)).const_sub (a-E)
    simpa using t
  apply le_of_tendsto h
  filter_upwards [eventually_ge_atTop Y] with z hz
  apply le_trans _ (product_lower (Y:=Y) (Z:=z) (by omega) (by omega))
  rw [factor_formula,div_div]
  apply sub_le_sub_right
  have e : 1-2*E ≤ ∏ p ∈ between Y z, (1-1/(p:ℝ)^2) := by
    refine le_trans ?_ (product_loss _ fun p hp => (between_pr Y z p hp).1.pos)
    apply sub_le_sub_left
    rw [show 2*E = 2*log 4/(Y*log Y) by unfold E; ring]
    exact prime_tail hy hz
  obtain ⟨u,v⟩ := approx_bounds Y
  refine le_trans ?_ (mul_le_mul_of_nonneg_left e u)
  unfold a
  linarith [mul_le_mul_of_nonneg_right v hE]

theorem cube_bound {Y : ℕ} (hy : 2 ≤ Y) : Y^3 ≤ 4^Y := by
  induction Y,hy using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have h := Nat.pow_le_pow_left (by omega : 2*(n+1) ≤ 3*n) 3
    rw [pow_succ 4]
    nlinarith

theorem log_error {Y : ℕ} (hy : 1 < Y) :
    |C₁-(approxC Y:ℝ)| ≤ log 4/(Y*log Y) := by
  rw [abs_le]
  refine ⟨by linarith [log_lower hy],?_⟩
  have v := exponential_upper Y
  apply le_trans (sub_le_iff_le_add'.mpr v)
  have h : (1:ℝ) < Y := by exact_mod_cast hy
  have l := log_pos h
  have w : (Y:ℝ)^3 ≤ 4^Y := by exact_mod_cast cube_bound hy
  have c : 1 ≤ 2*log 4 := by
    have e := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<4)
    linarith
  field_simp
  linarith [mul_le_mul_of_nonneg_right c (by positivity : (0:ℝ) ≤ 4^Y),
    mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by linarith : (0:ℝ)<Y)) (sq_nonneg (Y:ℝ)),
    sq_nonneg (Y:ℝ)]

end
end First
