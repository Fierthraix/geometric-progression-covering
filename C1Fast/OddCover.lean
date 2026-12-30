import ProductLower
namespace First.OddCover
open Finset ReverseCover Filter Topology

def window (a b : ℕ) := (Ico a b).image (fun i => 2*i+1)

theorem in_window {a b x : ℕ} : x ∈ window a b ↔ 2*a < x ∧ x ≤ 2*b ∧ Odd x := by
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    rw [mem_Ico] at hi
    exact ⟨by omega,by omega,i,rfl⟩
  · rintro ⟨hx,hb,i,rfl⟩
    exact mem_image.mpr ⟨i,mem_Ico.mpr (by omega),rfl⟩

theorem card_window (a b : ℕ) : (window a b).card = b-a := by
  rw [window,card_image_of_injective,Nat.card_Ico]
  intro x y h
  dsimp only at h
  omega

def chain (n m : ℕ) := (range (8*n)).image (fun i => 2^i*m)

theorem chain_cost (n m : ℕ) (hm : 0 < m) : F (chain n m) ≤ 2 := by
  apply cheap (Plan.line (by exact_mod_cast hm : (0:ℝ) < m) (by norm_num : (1:ℝ) < 2) ?_)
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact ⟨i,by simp [mul_comm]⟩

theorem split_chains (n : ℕ) : F (Icc 1 (8*n)) ≤ 3*n + F (window n (4*n)) := by
  let A := (window 0 n).biUnion (chain n)
  let E := (window n (2*n)).image (2 * ·)
  have inc : Icc 1 (8*n) ⊆ (A ∪ E) ∪ window n (4*n) := by
    intro x hx
    obtain ⟨px,b⟩ := mem_Icc.mp hx
    obtain ⟨i,m,hm,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : x ≠ 0)
    have pm : 0 < m := Nat.pos_of_dvd_of_pos (dvd_mul_left _ _) px
    by_cases u : m ≤ 2*n
    · have hi : i < 8*n := (Nat.lt_two_pow_self (n:=i)).trans_le
        ((Nat.le_mul_of_pos_right _ pm).trans b)
      exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr
        ⟨m,in_window.mpr ⟨by omega,u,hm⟩,mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩⟩))
    have h : i < 2 := by
      by_contra! h
      have t := (Nat.mul_le_mul_right m (Nat.pow_le_pow_right (by decide : 0 < 2) h)).trans b
      norm_num at t
      omega
    interval_cases i
    · simp only [pow_zero,one_mul] at b ⊢
      exact mem_union_right _ (in_window.mpr ⟨by omega,by omega,hm⟩)
    · simp only [pow_one] at b ⊢
      exact mem_union_left _ (mem_union_right _ (mem_image.mpr
        ⟨m,in_window.mpr ⟨by omega,by omega,hm⟩,rfl⟩))
  have c : F A ≤ 2*n := by
    refine (multi _ _).trans ((sum_le_sum fun m hm => chain_cost n m ?_).trans ?_)
    · exact lt_of_le_of_lt (Nat.zero_le _) (in_window.mp hm).1
    · simp [card_window,mul_comm]
  have d : F E ≤ n :=
    (trivialF _).trans (card_image_le.trans (by rw [card_window]; omega))
  exact (mono inc).trans ((sub _ _).trans
    (Nat.add_le_add ((sub A E).trans (by omega)) (le_refl _)))


end First.OddCover
