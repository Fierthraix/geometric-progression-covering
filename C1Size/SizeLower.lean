import Collect
namespace First.Tiles
open Finset First.Compact Filter Real

theorem cardinal_band {S : Targets} {Y k : ℕ} (t : Tile S) (b : S.card ≤ 2^k)
    (hy : 0 < Y) (h : 3200+2*k ≤ (Pairs.band Y).card) :
    (k:ℝ)/(25600*(Y:ℝ)^2) ≤ (price S:ℝ) - sInf Source.values := by
  obtain ⟨R,c⟩ := t.2.2
  obtain ⟨Z,sign,m⟩ := (sharp_source.1.and
    (eventually_ge_atTop (max (4*Y) (S.sup id)))).exists
  have hz : 4*Y ≤ Z := (le_max_left _ _).trans m
  have s : Smooth S Z := fun x hx p _ d =>
    (Nat.le_of_dvd (t.1 _ hx) d).trans ((le_sup (f:=id) hx).trans ((le_max_right _ _).trans m))
  let T := Pairs.band Y \ marked S Y
  have a : (atoms S).card ≤ k := (Nat.pow_le_pow_iff_right (by decide : (1:ℕ)<2)).mp
    ((atom_count t).trans b)
  have count : (3200:ℚ)+k ≤ T.card := by
    have r : (Pairs.band Y).card - (marked S Y).card ≤ T.card := le_card_sdiff _ _
    have n := (mark_count S Y).trans a
    exact_mod_cast (show 3200+k ≤ T.card by omega)
  obtain ⟨J,j,_,g⟩ := collect (T:=T) t c hz sdiff_subset (fun _ hp => (mem_sdiff.mp hp).2)
    Y hy (fun _ hp => (Pairs.data (mem_sdiff.mp hp).1).1.le)
  have sum : (∑ _p ∈ T, (1:ℚ)/(4*Y)^2) ≤ ∑ p ∈ T, wt p := by
    apply sum_le_sum
    intro i hi
    have p := (Pairs.data (mem_sdiff.mp hi).1).2.2.1.pos
    have v : (i:ℚ) ≤ 4*Y := by exact_mod_cast (Pairs.data (mem_sdiff.mp hi).1).2.1
    unfold wt
    gcongr
  rw [sum_const,nsmul_eq_mul] at sum
  have loss : (k:ℚ)/(1600*(Y:ℚ)^2) ≤ (∑ r ∈ T, wt r)/100 - 2*wt Y := by
    refine le_trans ?_ (sub_le_sub (div_le_div_of_nonneg_right sum (by norm_num)) le_rfl)
    unfold wt
    field_simp
    linarith
  have u := base_weight t hy (show 2 ≤ Z by omega)
  have p := alpha_pos Z
  have q := recip_pos t
  have gain : (k:ℚ)/(25600*(Y:ℚ)^2) ≤ price S - approxC Z := by
    have v := g.trans (benefit_mono t (positive_labels Z R) j)
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left v
      (show 0 ≤ alpha Z * recip S by positivity)).trans (ledger t s c))
    rw [← mul_assoc]
    refine le_trans ?_ (mul_le_mul u loss (by positivity) (by linarith))
    exact le_of_eq (by ring)
  have w := (Rat.cast_le (K:=ℝ)).mpr gain
  simp only [Rat.cast_div,Rat.cast_mul,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_pow,Rat.cast_sub] at w
  linarith

theorem cardinal_low : ∀ᶠ k : ℕ in atTop, ∀ S : Targets, Tile S → S.card ≤ 2^k →
    1/(430000000*(k:ℝ)*(log k)^2) ≤ (price S:ℝ) - sInf Source.values := by
  filter_upwards [eventually_ge_atTop (2:ℕ),large_spec,large_band,log_large] with k hk s m l S t n
  obtain ⟨i,_,u,_⟩ := s
  have p : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have z : 0 < log (k:ℝ) := by linarith
  have y : 0 < large k := by omega
  apply le_trans _ (cardinal_band t n y (by omega))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have b := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) (large k)) u 2
  nlinarith [sq_nonneg ((k:ℝ)*log k)]

end First.Tiles

