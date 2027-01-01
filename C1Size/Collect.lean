import Benefits
namespace First.Tiles
open Finset First.Compact
noncomputable section

theorem collect {T S : Targets} {Y Z : ℕ} {R : Set ℕ} (t : Tile S) (c : Complement S R)
    (hz : 4*Y ≤ Z) (sub : T ⊆ Pairs.band Y) (un : ∀ p ∈ T, p ∉ marked S Y)
    (z : ℕ) (pz : 0 < z) (low : ∀ p ∈ T, z ≤ p) :
    ∃ J ⊆ labels Z R, (∀ x ∈ J, ∀ r ∈ Pairs.band Y, r ∣ x → r ∈ T) ∧
      recip (baseSet S Y Z) * ((∑ r ∈ T, wt r)/100 - 2*wt z) ≤ benefit S J := by
  let U := baseSet S Y Z
  have w := rec_nonneg U
  induction T using Finset.strongInductionOn generalizing z with
  | _ T ih =>
    by_cases tiny : T.card ≤ 1
    · refine ⟨∅,empty_subset _,by simp,?_⟩
      have p : 0 ≤ wt z := by unfold wt; positivity
      have v : (∑ i ∈ T, wt i) ≤ wt z := by
        refine (sum_le_sum (fun i hi => wt_mono pz (low i hi))).trans ?_
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_of_le_one_left p (by exact_mod_cast tiny)
      exact (mul_nonpos_of_nonneg_of_nonpos w (by linarith)).trans (benefit_nonneg t (by simp [Pos]))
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

    have x := sub hp
    have y := sub mq
    have pq := (Pairs.data y).2.2.1.pos
    obtain ⟨J,j,rem,g⟩ := ih B subB (bs.trans sub) (fun i hi => un i (bs hi))
      q pq (fun i hi => A.min'_le i (mem_erase.mp hi).2)
    let I := blocks (pairs p q) U
    have ii : I ⊆ labels Z R := pair_cover t c hz x y (un p hp) (un q mq)
    have d : Disjoint I J := by
      apply disjoint_left.mpr
      intro i hi hj
      obtain ⟨a,ma,u,_,rfl⟩ := blocks_mem.mp hi
      have v : p ∣ a ∨ q ∣ a := by
        simp only [pairs,mem_insert,mem_singleton] at ma
        rcases ma with rfl|rfl|rfl
        · exact Or.inl (dvd_pow_self _ (by decide))
        · exact Or.inl (dvd_mul_right _ _)
        · exact Or.inr (dvd_pow_self _ (by decide))
      rcases v with v|v
      · have r := rem _ hj p x (v.trans (dvd_mul_right _ _))
        exact (mem_erase.mp (mem_erase.mp r).2).1 rfl
      have r := rem _ hj q y (v.trans (dvd_mul_right _ _))
      exact (mem_erase.mp r).1 rfl
    refine ⟨I ∪ J,union_subset ii j,?_,?_⟩
    · intro i hi r hr dv
      rcases mem_union.mp hi with e|e
      · rcases pair_only x y hr e dv with rfl|rfl <;> assumption
      exact bs (rem i e r hr dv)
    have v := pair_benefit (Z:=Z) t x y l
    have f := benefit_union t (fun _ h => positive_labels Z R _ (ii h))
      (fun _ h => positive_labels Z R _ (j h)) d
    have e : (∑ r ∈ T, wt r) = wt p + (wt q + ∑ r ∈ B, wt r) := by
      rw [← add_sum_erase T wt hp]
      congr 1
      exact (add_sum_erase A wt hq).symm
    rw [e]

    apply le_trans _ f
    apply le_trans _ (add_le_add v g)
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ w
    linarith [wt_mono (Pairs.data x).2.2.1.pos l.le,wt_mono pz (low p hp)]

end
end First.Tiles

