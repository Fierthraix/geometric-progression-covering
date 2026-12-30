import Closed
namespace First
open Finset ReverseCover Filter Topology

theorem cap_bound (Y b n : ℕ) : (smallLoss Y b n).card * 2^(2*Y) ≤ Y*n := by
  let I := (Icc 1 Y).filter fun i : ℕ => 2 ≤ i
  let f (p : ℕ) := multiples n (p^(2*Y))
  have s : smallLoss Y b n ⊆ I.biUnion f := by
    intro x hx
    obtain ⟨h,g⟩ := mem_filter.mp hx
    obtain ⟨u,v⟩ := mem_Icc.mp h
    obtain ⟨p,hp,l,t⟩ := omission u g
    exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨hp,l⟩,member u v t⟩
  have z (i) (hi : i ∈ I) : (f i).card ≤ n/2^(2*Y) :=
    (size _ _).trans (Nat.div_le_div_left (Nat.pow_le_pow_left (mem_filter.mp hi).2 _)
      (by positivity))
  have c : I.card ≤ Y := (card_filter_le _ _).trans (by simp [Nat.card_Icc])
  have h : (smallLoss Y b n).card ≤ Y*(n/2^(2*Y)) := by
    exact (card_le_card s).trans (card_biUnion_le.trans ((sum_le_sum z).trans
      (by simp only [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ c)))
  refine (Nat.mul_le_mul_right _ h).trans ?_
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)

theorem exponential_upper (Y : ℕ) :
    C₁ ≤ (approxC Y:ℝ) + (Y:ℝ)/(2*4^Y) := by
  obtain ⟨L,lim⟩ := core_converges
  let M := modulus Y 1
  have e : C₁ = L/2 := (least lim).csInf_eq
  have a : (approxC Y:ℝ) = slope M/2 := by
    unfold approxC slope sample M
    dsimp only
    rw [numerator_eq (modpos Y 1)]
    push_cast
    ring
  have b : L - slope M ≤ (Y:ℝ)/4^Y := by
    apply le_of_tendsto (lim.sub (sample_limit (modpos Y 1)))
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have h : F (Icc 1 n)*4^Y ≤ model M n*4^Y + Y*n := by
      have g := Nat.mul_le_mul_right (4^Y) (model_upper Y n)
      have c := cap_bound Y 1 n
      rw [pow_mul,show (2:ℕ)^2 = 4 by decide] at c
      rw [add_mul] at g
      exact g.trans (Nat.add_le_add_left c _)
    have u : (F (Icc 1 n):ℝ)*4^Y ≤ model M n*(4:ℝ)^Y + (Y:ℝ)*n := by exact_mod_cast h
    have q : (0:ℝ) < n := by exact_mod_cast hn
    change core n - sample M n ≤ (Y:ℝ)/4^Y
    unfold core sample
    field_simp
    linarith
  rw [a,e,show (Y:ℝ)/(2*4^Y) = Y/4^Y/2 by ring]
  linarith

end First

