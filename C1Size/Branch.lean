import Sparse
namespace First.Sparse
open Finset
abbrev Menu := Finset Targets

def choices (D : Menu) (x : ℕ) := insert ({x}:Targets) (D.filter fun B => x ∈ B)

theorem single_choice (D : Menu) (x : ℕ) : ({x}:Targets) ∈ choices D x := mem_insert_self _ _

theorem contains {x : ℕ} {D : Menu} {B : Targets} (h : B ∈ choices D x) : x ∈ B := by
  rcases mem_insert.mp h with rfl|w
  · exact mem_singleton_self _
  · exact (mem_filter.mp w).2

theorem witness {M n x : ℕ} {A S : Targets} (bd : A ⊆ Icc 1 M)
    (plan : Plan S n) (s : S ⊆ A) (hx : x ∈ S) :
    ∃ B ∈ choices (lines M A) x, min 2 B.card + F (S \ B) ≤ n := by
  induction plan with
  | points S =>
    refine ⟨{x},single_choice _ _,?_⟩
    have e := card_pos.mpr (show S.Nonempty from ⟨x,hx⟩)
    have u := trivialF (S \ {x})
    rw [sdiff_singleton_eq_erase,card_erase_of_mem hx] at u
    rw [sdiff_singleton_eq_erase,card_singleton]
    omega
  | @line S u q _ hq onS =>
    by_cases big : 2 < S.card
    · obtain ⟨B,hB,b⟩ := encode s bd hq onS big
      refine ⟨B,mem_insert_of_mem (mem_filter.mpr ⟨hB,b hx⟩),?_⟩
      rw [sdiff_eq_empty_iff_subset.mpr b,emptyF,add_zero]
      exact min_le_left _ _
    · refine ⟨{x},single_choice _ _,?_⟩
      have u := trivialF (S.erase x)
      rw [card_erase_of_mem hx] at u
      rw [sdiff_singleton_eq_erase,card_singleton]
      omega
  | @join P Q m n pm qn ih jh =>
    rcases mem_union.mp hx with e|e
    · obtain ⟨B,hB,l⟩ := ih (subset_union_left.trans s) e
      have v : (P ∪ Q) \ B ⊆ (P \ B) ∪ Q := by
        intro z hz
        simp only [Finset.mem_sdiff,mem_union] at hz ⊢
        tauto
      have t := (mono v).trans (sub _ _)
      exact ⟨B,hB,by have := cheap qn; omega⟩
    · obtain ⟨B,hB,l⟩ := jh (subset_union_right.trans s) e
      have v : (P ∪ Q) \ B ⊆ P ∪ (Q \ B) := by
        intro z hz
        simp only [Finset.mem_sdiff,mem_union] at hz ⊢
        tauto
      have t := (mono v).trans (sub _ _)
      exact ⟨B,hB,by have := cheap pm; omega⟩

/-- Choose a line through the least remaining point, or pay one for that point.
The dictionary is built once for the full input and stays fixed. -/
def go (D : Menu) : ℕ → Targets → ℕ
  | 0, S => S.card
  | k+1, S =>
    if hs : S.Nonempty then
      let x := S.min' hs
      (choices D x).inf' ⟨_,single_choice D x⟩
        (fun B => min 2 B.card + go D k (S \ B))
    else 0

theorem go_correct {M k : ℕ} {A S : Targets} (bd : A ⊆ Icc 1 M)
    (s : S ⊆ A) (b : S.card ≤ k) : go (lines M A) k S = F S := by
  induction k generalizing S with
  | zero =>
    have e := card_eq_zero.mp (Nat.eq_zero_of_le_zero b)
    simp [go,e]
  | succ k ih =>
    rw [go]
    split
    next hs =>
      let x := S.min' hs
      have hx : x ∈ S := S.min'_mem _
      have step (B) (hB : B ∈ choices (lines M A) x) : go (lines M A) k (S \ B) = F (S \ B) := by
        have v : S \ B ⊂ S := (ssubset_iff_of_subset sdiff_subset).mpr
          ⟨x,hx,fun w => (Finset.mem_sdiff.mp w).2 (contains hB)⟩
        exact ih (sdiff_subset.trans s) (by have := card_lt_card v; omega)
      apply le_antisymm
      · obtain ⟨B,hB,w⟩ := witness bd (best S) s hx
        refine (inf'_le _ hB).trans ?_
        rw [step B hB]
        exact w
      · apply le_inf'
        intro B hB
        rw [step B hB]
        have e : S ⊆ B ∪ (S \ B) := by
          intro t ht
          simp only [mem_union,Finset.mem_sdiff,ht]
          tauto
        have m : F B ≤ min 2 B.card := by
          refine le_min ?_ (trivialF _)
          rcases mem_insert.mp hB with rfl|w
          · exact (trivialF _).trans (by simp)
          · exact decode bd (mem_filter.mp w).1
        exact (mono e).trans ((sub _ _).trans (Nat.add_le_add_right m _))
    next hs => rw [not_nonempty_iff_eq_empty.mp hs,emptyF]

def evaluate (M : ℕ) (A : Targets) := go (lines M A) A.card A

theorem evaluate_correct {M : ℕ} {A : Targets} (bd : A ⊆ Icc 1 M) :
    evaluate M A = F A := go_correct bd Subset.rfl le_rfl

end First.Sparse

