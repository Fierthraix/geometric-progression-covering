import TripleGain
namespace First.Pairs
open Finset ReverseCover
noncomputable section

variable {Y n : ℕ}

/-- Pair the two smallest remaining primes. The term at the second prime pays
for the boundary term of the recursive call. At most one prime is left over. -/
theorem combine (hy : 0 < Y) (g : Ready Y n) (S : Targets) (hs : S ⊆ band Y)
    (z : ℕ) (hz : 0 < z) (low : ∀ r ∈ S, z ≤ r) :
    ∃ I ⊆ rough (modulus Y 1) n,
      (∀ t ∈ I, ∀ r ∈ band Y, r ∣ t → r ∈ S) ∧
      200*F (group Y n I) + S.card*(n/(4*Y)^2) ≤
        200*fee Y n I + 400*(n/z^2) + n/(4*Y)^2 := by
  induction S using Finset.strongInductionOn generalizing z with
  | _ S ih =>
    by_cases tiny : S.card ≤ 1
    · refine ⟨∅,empty_subset _,by simp,?_⟩
      simp [group,fee]
      exact (Nat.mul_le_mul_right _ tiny).trans (by rw [one_mul]; exact Nat.le_add_left _ _)
    have h : S.Nonempty := card_pos.mp (by omega)
    let p := S.min' h
    have hp : p ∈ S := S.min'_mem _
    let A := S.erase p
    have ha : A.card = S.card-1 := card_erase_of_mem hp
    have a : A.Nonempty := card_pos.mp (by omega)
    let q := A.min' a
    have hq : q ∈ A := A.min'_mem _
    obtain ⟨ne,mq⟩ := mem_erase.mp hq
    have l : p < q := lt_of_le_of_ne (S.min'_le _ mq) ne.symm
    let B := A.erase q
    have hb : B.card = A.card-1 := card_erase_of_mem hq
    have bs : B ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
    have subB : B ⊂ S := (ssubset_iff_of_subset bs).mpr
      ⟨p,hp,fun e => (mem_erase.mp (mem_erase.mp e).2).1 rfl⟩
    have hq0 : 0 < q := hz.trans_le (low _ mq)
    obtain ⟨I,hi,conf,save⟩ := ih B subB (bs.trans hs) q hq0
      (fun r hr => A.min'_le r (mem_erase.mp hr).2)
    let T := triple Y n p q
    have dis : Disjoint T I := by
      refine disjoint_left.mpr ?_
      intro t ht hu
      rcases some_prime ht with d|d
      · exact (mem_erase.mp (mem_erase.mp (conf t hu p (hs hp) d)).2).1 rfl
      · exact (mem_erase.mp (conf t hu q (hs mq) d)).1 rfl
    refine ⟨T ∪ I,union_subset (triple_sub (hs hp) (hs mq)) hi,?_,?_⟩
    · intro t ht r hr d
      rcases mem_union.mp ht with e|e
      · rcases primes_triple (hs hp) (hs mq) e hr d with rfl|rfl <;> assumption
      · exact bs (conf t e r hr d)
    have u : fee Y n (T ∪ I) = fee Y n T + fee Y n I := sum_union dis
    have v : F (group Y n (T ∪ I)) ≤ F (group Y n T) + F (group Y n I) := by
      rw [group,union_biUnion]
      exact sub _ _
    have r := triple_gain hy g (hs hp) (hs mq) l
    have b := Nat.div_le_div_left (a:=n) (Nat.pow_le_pow_left (low _ hp) 2) (pow_pos hz 2)
    rw [u,show S.card = B.card + 2 by omega,add_mul]
    unfold T at *
    omega

theorem rep_cost {I : Targets} (hi : I ⊆ rough (modulus Y 1) n) :
    F (Icc 1 n) + fee Y n I ≤
      model (modulus Y 1) n + (smallLoss Y 1 n).card + F (group Y n I) := by
  let M := modulus Y 1
  let J := rough M n \ I
  have ej : fee Y n J + fee Y n I = model M n := sum_sdiff hi
  have c : F (group Y n J) ≤ fee Y n J := by
    apply (multi _ _).trans
    apply le_of_eq
    apply sum_congr rfl
    intro t ht
    have u := (mem_sdiff.mp ht).1
    rw [fibre_rep (modpos Y 1) u,scale _ _ (mem_Icc.mp (mem_filter.mp u).1).1]
    rfl
  have inc : Icc 1 n ⊆ (group Y n J ∪ group Y n I) ∪ smallLoss Y 1 n := by
    intro x hx
    by_cases r : regular M x
    · apply mem_union_left
      unfold group
      rw [← union_biUnion,sdiff_union_of_subset hi]
      obtain ⟨px,b⟩ := mem_Icc.mp hx
      exact mem_biUnion.mpr ⟨part M x,mem_filter.mpr
        ⟨mem_Icc.mpr ⟨partpos M px,(part_le _ _).trans b⟩,r⟩,mem_filter.mpr
          ⟨mem_filter.mpr ⟨hx,r⟩,rfl⟩⟩
    · exact mem_union_right _ (mem_filter.mpr ⟨hx,r⟩)
  have u := union_le inc
  have v := sub (group Y n J) (group Y n I)
  unfold M at *
  omega

theorem finite_saving (hy : 0 < Y) (g : Ready Y n) :
    200*F (Icc 1 n) + (band Y).card*(n/(4*Y)^2) ≤
    200*model (modulus Y 1) n + 200*(smallLoss Y 1 n).card +
      400*(n/Y^2) + n/(4*Y)^2 := by
  obtain ⟨I,hi,_,h⟩ := combine hy g (band Y) Subset.rfl Y hy fun _ hp => (data hp).1.le
  have := rep_cost hi
  omega

end
end First.Pairs
