import PairStep
namespace First.Tiles
open Finset First.Compact

theorem omitted {T S : Targets} (t : Tile S) (pr : Pr T)
    (miss : ∀ p ∈ T, unused S p) (z : ℕ) (hz : 0 < z) (low : ∀ p ∈ T, z ≤ p) :
    ∃ U : Targets, Tile U ∧ price U + (∑ p ∈ T, wt p)/900 ≤ price S + 2*wt z := by
  induction T using Finset.strongInductionOn generalizing S z with
  | _ T ih =>
    by_cases tiny : T.card ≤ 1
    · refine ⟨S,t,?_⟩
      have p : 0 ≤ wt z := by unfold wt; positivity
      have v : (∑ i ∈ T, wt i) ≤ wt z := by
        refine (sum_le_sum (fun i hi => wt_mono hz (low i hi))).trans ?_
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_of_le_one_left p (by exact_mod_cast tiny)
      linarith
    have h : T.Nonempty := card_pos.mp (by omega)
    let p := T.min' h
    have hp : p ∈ T := T.min'_mem _
    let A := T.erase p
    have ha : A.card = T.card-1 := card_erase_of_mem hp
    have a : A.Nonempty := card_pos.mp (by omega)
    let q := A.min' a
    have hq : q ∈ A := A.min'_mem _
    obtain ⟨ne,mq⟩ := mem_erase.mp hq
    have l : p < q := lt_of_le_of_ne (T.min'_le _ mq) ne.symm
    let B := A.erase q
    have bs : B ⊆ T := (erase_subset _ _).trans (erase_subset _ _)
    have subB : B ⊂ T := (ssubset_iff_of_subset bs).mpr
      ⟨p,hp,fun e => (mem_erase.mp (mem_erase.mp e).2).1 rfl⟩
    have pp := pr p hp
    have pq := pr q mq
    have w := blocks_tile t (pool_tile pp pq) (pool_away pp pq (miss p hp) (miss q mq))
    have m (r) (hr : r ∈ B) : unused (blocks (pool p q) S) r :=
      remains pp pq (pr r (bs hr)) (mem_erase.mp (mem_erase.mp hr).2).1
        (mem_erase.mp hr).1 (miss r (bs hr))
    obtain ⟨U,tu,g⟩ := ih B subB w (fun r hr => pr r (bs hr)) m q pq.pos
      (fun r hr => A.min'_le r (mem_erase.mp hr).2)
    refine ⟨U,tu,?_⟩
    have e : (∑ r ∈ T, wt r) = wt p + (wt q + ∑ r ∈ B, wt r) := by
      rw [← add_sum_erase T wt hp]
      congr 1
      exact (add_sum_erase A wt hq).symm
    rw [e]
    linarith [step t pp pq l (miss p hp) (miss q mq),wt_mono pp.pos l.le,wt_mono hz (low p hp)]

theorem omitted_gap {T S : Targets} (t : Tile S) (pr : Pr T)
    (miss : ∀ p ∈ T, unused S p) (z : ℕ) (hz : 0 < z) (low : ∀ p ∈ T, z ≤ p) :
    (∑ p ∈ T, (1:ℝ)/(p:ℝ)^2)/900 - 2/(z:ℝ)^2 <
      (price S:ℝ) - sInf Source.values := by
  obtain ⟨U,tu,g⟩ := omitted t pr miss z hz low
  have m := (Rat.cast_le (K:=ℝ)).mpr g
  simp only [wt,Rat.cast_div,Rat.cast_natCast,Rat.cast_sum,Rat.cast_pow,Rat.cast_one,
    Rat.cast_ofNat,Rat.cast_add,Rat.cast_mul] at m
  rw [show (2:ℝ)/(z:ℝ)^2 = 2*(1/(z:ℝ)^2) by ring]
  linarith [strict tu]

def Carries (P S : Targets) := ∀ x ∈ S, ∀ p : ℕ, p.Prime → p ∣ x → p ∈ P

theorem band_gap {Y k : ℕ} (hy : 0 < Y) (h : 28800+2*k ≤ (Pairs.band Y).card)
    {P S : Targets} (t : Tile S) (sup : Carries P S) (n : P.card ≤ k) :
    (k:ℝ)/(14400*(Y:ℝ)^2) ≤ (price S:ℝ) - sInf Source.values := by
  let T := Pairs.band Y \ P
  have pr : Pr T := fun _ hp => (Pairs.data (mem_sdiff.mp hp).1).2.2.1
  have m (p) (hp : p ∈ T) : unused S p :=
    fun x hx d => (mem_sdiff.mp hp).2 (sup x hx p (pr _ hp) d)
  have r := omitted_gap t pr m Y hy (fun _ hp => (Pairs.data (mem_sdiff.mp hp).1).1.le)
  have s : (28800:ℝ)+k ≤ T.card := by
    have b : (Pairs.band Y).card - P.card ≤ T.card := le_card_sdiff P (Pairs.band Y)
    exact_mod_cast (show 28800+k ≤ T.card by omega)
  have v : (∑ _p ∈ T, (1:ℝ)/(4*Y)^2) ≤ ∑ p ∈ T, (1:ℝ)/(p:ℝ)^2 := by
    apply sum_le_sum
    intro i hi
    have p := (pr i hi).pos
    have b : (i:ℝ) ≤ 4*Y := by exact_mod_cast (Pairs.data (mem_sdiff.mp hi).1).2.1
    gcongr
  rw [sum_const,nsmul_eq_mul] at v
  apply le_trans _ r.le
  refine le_trans ?_ (sub_le_sub (div_le_div_of_nonneg_right v (by norm_num)) le_rfl)
  field_simp
  linarith

end First.Tiles
