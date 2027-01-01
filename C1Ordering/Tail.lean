import Obstruction

namespace First.Spectrum
open Finset

def roots (b n : ℕ) := (Ioc b n).filter (fun p => p.Coprime b)
noncomputable def squares (b n : ℕ) := ∑ p ∈ roots b n, (1:ℝ)/(p:ℝ)^2

theorem telescope {b : ℕ} (p : 0 < b) (n : ℕ) :
    (∑ i ∈ Ioc b n, (1:ℝ)/(i:ℝ)^2) ≤ 1/(b:ℝ) := by
  by_cases h : b ≤ n
  · suffices (∑ i ∈ Ioc b n, (1:ℝ)/(i:ℝ)^2) ≤ 1/(b:ℝ)-1/(n:ℝ) by
      exact this.trans (sub_le_self _ (by positivity))
    induction n,h using Nat.le_induction with
    | base => simp
    | succ n h ih =>
      have u := p.trans_le h
      have w : (1:ℝ)/(n+1)^2 ≤ 1/n-1/(n+1) := by
        field_simp
        linarith
      rw [sum_Ioc_succ_top h,Nat.cast_succ]
      linarith
  have e : Ioc b n = ∅ := Ioc_eq_empty_of_le (by omega)
  rw [e,sum_empty]
  positivity

theorem general {b : ℕ} (p : 0 < b) (n : ℕ) : squares b n ≤ 1/(b:ℝ) :=
  (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)).trans
    (telescope p n)

theorem thirds (n : ℕ) : squares 3 n ≤ 1/4 := by
  let B : Targets := {4,5,7,8}
  have s : roots 3 n ⊆ B ∪ Ioc 9 n := by
    intro i hi
    obtain ⟨m,c⟩ := mem_filter.mp hi
    obtain ⟨l,u⟩ := mem_Ioc.mp m
    by_cases g : 9 < i
    · exact mem_union_right _ (mem_Ioc.mpr ⟨g,u⟩)
    apply mem_union_left
    interval_cases i <;> simp [B] at * <;> contradiction
  have d : Disjoint B (Ioc 9 n) := by
    apply disjoint_left.mpr
    intro i hi k
    simp only [B,mem_insert,mem_singleton] at hi
    have := (mem_Ioc.mp k).1
    omega
  unfold squares
  refine (sum_le_sum_of_subset_of_nonneg s (fun _ _ _ => by positivity)).trans ?_
  rw [sum_union d]
  apply (add_le_add le_rfl (telescope (by decide : 0<9) n)).trans
  norm_num [B]

theorem halves (n : ℕ) : squares 2 n ≤ 1/4 := by
  have t (k : ℕ) : (∑ i ∈ range k, (1:ℝ)/(2*i+3)^2) ≤ (1:ℝ)/4 - 1/(4*((k:ℝ)+1)) := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      have b : (1:ℝ)/(2*k+3)^2 ≤ 1/(4*(k+1))-1/(4*(k+1+1)) := by
        field_simp
        linarith
      rw [sum_range_succ,Nat.cast_succ]
      linarith
  let A := (range n).image (fun i => 2*i+3)
  have s : roots 2 n ⊆ A := by
    intro i hi
    obtain ⟨m,c⟩ := mem_filter.mp hi
    obtain ⟨l,u⟩ := mem_Ioc.mp m
    obtain ⟨a,e⟩ := Nat.coprime_two_right.mp c
    exact mem_image.mpr ⟨a-1,mem_range.mpr (by omega),by omega⟩
  unfold squares
  refine (sum_le_sum_of_subset_of_nonneg s (fun _ _ _ => by positivity)).trans ?_
  unfold A
  rw [sum_image (by intro i _ j _ h; dsimp at h; omega)]
  push_cast
  exact (t n).trans (sub_le_self _ (by positivity))

theorem quarter {b : ℕ} (h : 1 < b) (n : ℕ) : squares b n ≤ 1/4 := by
  rcases show b = 2 ∨ b = 3 ∨ 4 ≤ b by omega with rfl|rfl|v
  · exact halves n
  · exact thirds n
  exact (general (by omega : 0 < b) n).trans
    (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast v))

end First.Spectrum
