import MiddleSieve
namespace First.Spectrum
open Finset
open scoped Classical

theorem thin_matching {ι : Type} (T : Finset ι) (f : ι → Targets)
    (card : ∀ i ∈ T, (f i).card = 3)
    (thin : ∀ z, (T.filter fun i => z ∈ f i).card ≤ 2) :
    ∃ U ⊆ T, (U : Set ι).PairwiseDisjoint f ∧ T.card ≤ 4*U.card := by
  let D := T.powerset.filter fun U : Finset ι => (U : Set ι).PairwiseDisjoint f
  have e : ∅ ∈ D := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp⟩
  obtain ⟨U,h,m⟩ := D.exists_max_image Finset.card ⟨_,e⟩
  obtain ⟨s,d⟩ := mem_filter.mp h
  have a := mem_powerset.mp s
  refine ⟨U,a,d,?_⟩
  let W := U.biUnion f
  let R := fun z => (T \ U).filter fun i => z ∈ f i
  have sub : T \ U ⊆ W.biUnion R := by
    intro i hi
    obtain ⟨u,v⟩ := mem_sdiff.mp hi
    by_contra g
    have dis (j) (hj : j ∈ U) : Disjoint (f i) (f j) := disjoint_left.mpr fun z p q =>
      g (mem_biUnion.mpr ⟨z,mem_biUnion.mpr ⟨j,hj,q⟩,mem_filter.mpr ⟨hi,p⟩⟩)
    have w : insert i U ∈ D := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset u a),?_⟩
      intro x hx y hy ne
      rcases mem_insert.mp hx with rfl|xx <;> rcases mem_insert.mp hy with rfl|yy
      · exact (ne rfl).elim
      · exact dis _ yy
      · exact (dis _ xx).symm
      exact d xx yy ne
    have := m _ w
    rw [card_insert_of_notMem v] at this
    omega
  have bound (z) (hz : z ∈ W) : (R z).card ≤ 1 := by
    obtain ⟨j,hj,p⟩ := mem_biUnion.mp hz
    have t : insert j (R z) ⊆ (T.filter fun i => z ∈ f i) :=
      insert_subset (mem_filter.mpr ⟨a hj,p⟩) (filter_subset_filter _ sdiff_subset)
    have w := (card_le_card t).trans (thin z)
    rw [card_insert_of_notMem (fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 hj)] at w
    unfold R
    omega
  have u : (T \ U).card ≤ W.card := (card_le_card sub).trans
    (card_biUnion_le.trans ((sum_le_card_nsmul W _ 1 bound).trans (by simp)))
  have w : W.card = U.card * 3 := by
    unfold W
    rw [card_biUnion d,sum_congr rfl (fun i hi => card i (a hi)),
      sum_const,smul_eq_mul]
  rw [card_sdiff_of_subset a,w] at u
  omega

end First.Spectrum
