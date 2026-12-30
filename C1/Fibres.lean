import Sieve

namespace First
open Finset ReverseCover
noncomputable section
open scoped Classical

def rough (M n : ℕ) := (Icc 1 n).filter fun i => i.Coprime M
def localSet (M r : ℕ) := (Icc 1 r).filter fun i => i ∣ M
def localBill (M r : ℕ) := F (localSet M r)
def model (M n : ℕ) : ℕ := ∑ t ∈ rough M n, localBill M (n/t)
def represented (M n : ℕ) := (Icc 1 n).filter (regular M)

variable {M n t Y : ℕ}

theorem fibre_rep (hm : 0 < M) (ht : t ∈ rough M n) :
    fibre (part M) t (represented M n) = (localSet M (n/t)).image (t * ·) := by
  obtain ⟨mem,ct⟩ := mem_filter.mp ht
  have pt := (mem_Icc.mp mem).1
  ext x
  constructor
  · intro hx
    obtain ⟨h,eq⟩ := mem_filter.mp hx
    obtain ⟨px,nx⟩ := mem_Icc.mp (mem_filter.mp h).1
    have e := decomp M x
    rw [eq] at e
    refine mem_image.mpr ⟨x.gcd M,mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left _ px,
        (Nat.le_div_iff_mul_le pt).mpr ?_⟩,Nat.gcd_dvd_right x M⟩,e⟩
    rwa [mul_comm,e]
  · intro hx
    obtain ⟨s,h,rfl⟩ := mem_image.mp hx
    obtain ⟨a,d⟩ := mem_filter.mp h
    obtain ⟨ps,b⟩ := mem_Icc.mp a
    have e := part_eq hm ct d
    have le := (Nat.le_div_iff_mul_le pt).mp b
    rw [mul_comm] at le
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos pt ps,le⟩,
      by unfold regular; rw [e]; exact ct⟩,e⟩

theorem model_eq (hm : 0 < M) (n : ℕ) :
    model M n = ∑ t ∈ rough M n, F (fibre (part M) t (represented M n)) := by
  apply sum_congr rfl
  intro i hi
  rw [fibre_rep hm hi,scale _ _ (mem_Icc.mp (mem_filter.mp hi).1).1]
  rfl

theorem model_upper (Y n : ℕ) :
    F (Icc 1 n) ≤ model (modulus Y 1) n + (smallLoss Y 1 n).card := by
  let m := modulus Y 1
  have h : Icc 1 n ⊆ represented m n ∪ smallLoss Y 1 n := by
    intro x hx
    by_cases r : regular m x
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,r⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hx,r⟩)
  apply (union_le h).trans
  apply Nat.add_le_add_right
  rw [model_eq (modpos Y 1)]
  apply le_trans _ (multi _ _)
  apply mono
  intro x hx
  obtain ⟨a,b⟩ := mem_filter.mp hx
  obtain ⟨px,u⟩ := mem_Icc.mp a
  exact mem_biUnion.mpr ⟨part m x,mem_filter.mpr
    ⟨mem_Icc.mpr ⟨partpos m px,(part_le _ _).trans u⟩,b⟩,mem_filter.mpr ⟨hx,rfl⟩⟩

theorem model_lower (hY : 0 < Y) (n : ℕ) :
    model (modulus Y 1) n ≤ F (Icc 1 n) + (largeLoss Y n).card := by
  let m := modulus Y 1
  let W := (represented m n).filter (Retained Y)
  let B := largeLoss Y n
  let I := rough m n
  have s : W ⊆ Icc 1 n := (filter_subset _ _).trans (filter_subset _ _)
  have rigid : ∀ S ⊆ W, ∀ u q, On S u q → 2 < S.card →
      ∀ x ∈ S, ∀ y ∈ S, part m x = part m y := by
    intro S g u q onS sz x hx y hy
    have r (v) (hv : v ∈ S) : Retained Y v := (mem_filter.mp (g hv)).2
    have reg (v) (hv : v ∈ S) : regular m v :=
      (mem_filter.mp (mem_filter.mp (g hv)).1).2
    exact rough_eq hY (r x hx).1 (r y hy).1 (Nat.coprime_one_right _)
      (Nat.coprime_one_right _) (reg x hx) (reg y hy)
      (confined S r onS sz x hx y hy)
  have ub : ∑ i ∈ I, (fibre (part m) i B).card ≤ B.card := by
    unfold fibre
    rw [sum_card_fiberwise_eq_card_filter]
    exact card_filter_le _ _
  rw [model_eq (modpos Y 1)]
  apply le_trans _ (Nat.add_le_add ((split_le (part m) I W rigid).trans (mono s)) ub)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  apply union_le
  intro x hx
  obtain ⟨a,e⟩ := mem_filter.mp hx
  by_cases r : Retained Y x
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨a,r⟩,e⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp a).1,r⟩,e⟩)

end
end First
