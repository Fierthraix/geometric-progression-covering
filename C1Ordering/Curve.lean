import Increment
namespace First.Spectrum
open Finset
open scoped Classical

theorem same_bin {x y K : ℕ} (p : 0 < K) (e : x/K = y/K) : x < y+K := by
  have h := Nat.mod_add_div x K
  rw [e] at h
  have := Nat.mod_lt x p
  have := Nat.mul_div_le y K
  omega

noncomputable def arc (b k h : ℕ) :=
  (Ico b (2*b)).filter fun x => ∃ y, b ≤ y ∧ y < 2*b ∧ k*quad b x = h*quad b y

theorem arc_card {b k h K : ℕ} (pb : 0 < b) (pk : 0 < k) (ph : 0 < h)
    (ne : k ≠ h) (pK : 0 < K) :
    (arc b k h).card ≤ K*K + (4*b/K+1) := by
  let S := arc b k h
  have data (x) (hx : x ∈ S) : ∃ y ∈ Ico b (2*b), k*quad b x = h*quad b y := by
    obtain ⟨_,y,l,r,e⟩ := mem_filter.mp hx
    exact ⟨y,mem_Ico.mpr ⟨l,r⟩,e⟩
  choose! f hf eq using data
  have mono (x) (hx : x ∈ S) (y) (hy : y ∈ S) (l : x < y) : f x < f y := by
    have r := Nat.mul_lt_mul_of_pos_left (quad_strict b l) pk
    rw [eq x hx,eq y hy] at r
    exact (quad_strict b).lt_iff_lt.mp (Nat.lt_of_mul_lt_mul_left r)
  let P := fun x => ∃ y ∈ S, x < y ∧ y-x < K ∧ f y-f x < K
  have close : (S.filter P).card ≤ K*K := by
    have r (x) (hx : x ∈ S.filter P) :
        ∃ t ∈ (range K) ×ˢ (range K), 0 < t.2 ∧ k*quad b (x+t.1) = h*quad b (f x+t.2) := by
      obtain ⟨m,y,hy,l,a,c⟩ := mem_filter.mp hx
      have u := mono x m y hy l
      refine ⟨(y-x,f y-f x),mem_product.mpr ⟨mem_range.mpr a,mem_range.mpr c⟩,Nat.sub_pos_of_lt u,?_⟩
      simpa only [Nat.add_sub_of_le l.le,Nat.add_sub_of_le u.le] using eq y hy
    choose! t ht pt ft using r
    suffices (S.filter P).card ≤ ((range K) ×ˢ (range K)).card by simpa using this
    refine card_le_card_of_injOn t ht ?_
    intro x hx y hy e
    have a := ft y hy
    rw [← e] at a
    exact fixed_step pb pk ph ne (pt x hx) (eq x (mem_filter.mp hx).1) (ft x hx)
      (eq y (mem_filter.mp hy).1) a
  have far : (S.filter (fun x => ¬P x)).card ≤ 4*b/K + 1 := by
    let g := fun x => (x+f x)/K
    suffices (S.filter (fun x => ¬P x)).card ≤ (range (4*b/K+1)).card by simpa using this
    have lt (x) (hx : x ∈ S.filter (fun x => ¬P x)) (y) (hy : y ∈ S.filter (fun x => ¬P x))
        (e : g x = g y) (l : x < y) : False := by
      obtain ⟨m,n⟩ := mem_filter.mp hx
      have u := (mem_filter.mp hy).1
      have := mono x m y u l
      have := same_bin pK (show (y+f y)/K = (x+f x)/K from e.symm)
      exact n ⟨y,u,l,by omega,by omega⟩
    refine card_le_card_of_injOn g ?_ ?_
    · intro x hx
      have m := (mem_filter.mp hx).1
      have := (mem_Ico.mp (mem_filter.mp m).1).2
      have := (mem_Ico.mp (hf x m)).2
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
    intro x hx y hy e
    exact le_antisymm (le_of_not_gt (lt y hy x hx e.symm)) (le_of_not_gt (lt x hx y hy e))
  exact (card_filter_add_card_filter_not (s:=S) P).symm.le.trans (Nat.add_le_add close far)

end First.Spectrum
