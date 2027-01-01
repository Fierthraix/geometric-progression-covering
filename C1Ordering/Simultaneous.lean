import LowerDensity
namespace First.Ordering
open Finset Filter Spectrum
noncomputable section
open scoped Classical

variable {k D i j R n : ℕ} {A B : ℕ → ℕ}

def densityFactor (n : ℕ) := fee n.primeFactors
def deficit (n : ℕ) := 1/2 - H n

theorem density_factor (f : Forms k D A B) {F : ℝ} (p : 0 < F) (N : ℕ) :
    positiveDensity fun n => N ≤ n ∧ ∀ i j, i < j → j < k →
      F * densityFactor (form A B j n) < densityFactor (form A B i n) := by
  let R := D^2 + 12*k+1
  have pr : 0 < R := by unfold R; omega
  have r : D^2 ≤ R := by unfold R; omega
  have v := fee_pos (small_primes R)
  let C := 2*F/fee R.primesLE
  have pc : 0 < C := by unfold C; positivity
  obtain ⟨P,g⟩ := prime_lists R k pc
  obtain ⟨a,ha,w⟩ := preset f r g (N+1)
  let M := period k P
  let U := fun i => form A B i a
  let V := fun i => A i * M
  apply density_transfer g.period_pos a
  have l : 12*k ≤ R := by unfold R; omega
  filter_upwards [many_clean pr l U V] with m hm
  refine hm.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro t ht
  obtain ⟨h,u⟩ := mem_filter.mp ht
  simp only [mem_filter]
  refine ⟨h,by omega,?_⟩
  intro i j e q
  have d (z) (hz : z < k) := controlled f r g (show 0 < a by omega) (w t) hz (u z hz)
  have c := g.ratio i j e q
  unfold C at c
  rw [div_mul_eq_mul_div,div_lt_iff₀ v] at c
  unfold densityFactor
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (d j q).2 p.le) ?_
  exact lt_of_lt_of_le (by linarith : F * fee (P j) < fee (P i) * fee R.primesLE / 2)
    (d i (by omega)).1

theorem eventual_comparison : ∀ᶠ n : ℕ in atTop,
    densityFactor n ≤ 1152*(n:ℝ)*deficit n ∧ (n:ℝ)*deficit n ≤ densityFactor n := by
  filter_upwards [endpoint_order,eventually_gt_atTop (0:ℕ)] with n h p
  rw [fee_formula] at h
  unfold deficit densityFactor
  obtain ⟨l,u⟩ := h
  field_simp at l u
  exact ⟨by linarith,by linarith⟩

theorem simultaneous (f : Forms k D A B) {C : ℝ} (c : 0 < C) :
    positiveDensity fun n => 0 < n ∧ ∀ i j, i < j → j < k →
      C * deficit (form A B j n) < deficit (form A B i n) := by
  obtain ⟨N,h⟩ := eventually_atTop.mp eventual_comparison
  have d := f.d
  have p : 0 < (1152:ℝ)*D*C := by positivity
  apply (density_factor f p (N+1)).mono
  intro n g
  obtain ⟨l,q⟩ := g
  have pn : 0 < n := by omega
  refine ⟨pn,?_⟩
  intro i j ij hj
  have hi : i < k := by omega
  let x := form A B i n
  let y := form A B j n
  have xa : n ≤ x := (f.rate i hi pn).1
  have xb : (x:ℝ) ≤ (D:ℝ)*n := by exact_mod_cast (f.rate i hi pn).2
  have ya : n ≤ y := (f.rate j hj pn).1
  have yb : (x:ℝ) ≤ (D:ℝ)*y := xb.trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast ya) (by positivity))
  have u := (h x (by omega)).1
  have v := (h y (by omega)).2
  have z : 0 < deficit y := sub_pos.mpr (strict_half (pn.trans_le ya))
  have w := mul_le_mul_of_nonneg_left v p.le
  have m := mul_le_mul_of_nonneg_right yb (show 0 ≤ C*deficit y by positivity)
  have r : (1152:ℝ)*D*C*densityFactor y < densityFactor x := q _ _ ij hj
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 1152*(x:ℝ))
  change 1152*(x:ℝ)*(C*deficit y) < 1152*(x:ℝ)*deficit x
  linarith

end
end First.Ordering
