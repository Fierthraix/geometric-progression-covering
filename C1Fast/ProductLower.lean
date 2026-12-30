import Sift
namespace First
open Finset ReverseCover Filter Topology
noncomputable section
open scoped Classical

def between (Y Z : ℕ) := (Ioc Y Z).filter Nat.Prime

theorem between_pr (Y Z : ℕ) (p : ℕ) (h : p ∈ between Y Z) :
    Nat.Prime p ∧ p.Coprime (modulus Y 1) := by
  obtain ⟨r,pr⟩ := mem_filter.mp h
  exact ⟨pr,pr.coprime_iff_not_dvd.mpr (fun d =>
    (mem_Ioc.mp r).1.not_ge (prime_small pr d))⟩

theorem kept_lower {Y : ℕ} (hy : 0 < Y) (Z n : ℕ) :
    kept (modulus Y 1) (between Y Z) n ≤ F (Icc 1 n) + (largeLoss Z n).card := by
  let m := modulus Y 1
  let W := (represented m n).filter (Retained Y)
  let B := largeLoss Z n
  let I := sift m (between Y Z) n
  have s : W ⊆ Icc 1 n := (filter_subset _ _).trans (filter_subset _ _)
  have rigid : ∀ S ⊆ W, ∀ u q, On S u q → 2 < S.card →
      ∀ x ∈ S, ∀ y ∈ S, part m x = part m y := by
    intro S g u q onS sz x hx y hy'
    have r (v) (hv : v ∈ S) : Retained Y v := (mem_filter.mp (g hv)).2
    have reg (v) (hv : v ∈ S) : regular m v :=
      (mem_filter.mp (mem_filter.mp (g hv)).1).2
    exact rough_eq hy (r x hx).1 (r y hy').1 (Nat.coprime_one_right _)
      (Nat.coprime_one_right _) (reg x hx) (reg y hy')
      (confined S r onS sz x hx y hy')
  have ub : ∑ i ∈ I, (fibre (part m) i B).card ≤ B.card := by
    unfold fibre
    rw [sum_card_fiberwise_eq_card_filter]
    exact card_filter_le _ _
  apply le_trans _ (Nat.add_le_add ((split_le (part m) I W rigid).trans (mono s)) ub)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have a : i ∈ rough m n := (mem_filter.mp hi).1
  have eq : localBill m (n/i) = F (fibre (part m) i (represented m n)) := by
    rw [fibre_rep (modpos Y 1) a,scale _ _ (mem_Icc.mp (mem_filter.mp a).1).1]
    rfl
  rw [eq]
  apply union_le
  intro x hx
  obtain ⟨ax,e⟩ := mem_filter.mp hx
  have v := (mem_filter.mp ax).1
  by_cases r : Retained Z x
  · refine mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨ax,r.1,?_⟩,e⟩)
    intro p py pr d
    by_cases pz : Z < p
    · exact r.2 p pz pr d
    have pp : p ∈ between Y Z := mem_filter.mpr ⟨mem_Ioc.mpr ⟨py,le_of_not_gt pz⟩,pr⟩
    have c : (p^2).Coprime (x.gcd m) :=
      ((between_pr Y Z p pp).2.pow_left _).of_dvd_right (Nat.gcd_dvd_right x m)
    apply (sift_spec.mp hi).2.2.2 p pp
    rw [← e]
    exact c.dvd_of_dvd_mul_right (by rw [decomp]; exact d)
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨v,r⟩,e⟩)

def factorQ (Y Z : ℕ) : ℚ :=
  (↑(∏ p ∈ between Y Z, (p^2-1) : ℕ) : ℚ) / (↑(∏ p ∈ between Y Z, p^2 : ℕ) : ℚ)

theorem sift_period_pos (Y Z : ℕ) :
    0 < siftPeriod (modulus Y 1) (between Y Z) := by
  have h := modpos Y 1
  exact mul_pos (mul_pos h h) (prod_pos fun p hp => pow_pos (between_pr _ _ p hp).1.pos _)

theorem kept_ratio {k : ℕ} (hk : 0 < k) (Y Z : ℕ) :
    let M := modulus Y 1
    let D := between Y Z
    let n := k*siftPeriod M D
    (kept M D n:ℝ)/n = 2*(approxC Y:ℝ)*(factorQ Y Z:ℝ) := by
  have h : (0:ℝ) < k := by exact_mod_cast hk
  have u : (0:ℝ) < modulus Y 1 := by exact_mod_cast modpos Y 1
  have v : (0:ℝ) < ↑(∏ p ∈ between Y Z, p^2 : ℕ) := by
    exact_mod_cast (prod_pos fun p hp => pow_pos (between_pr Y Z p hp).1.pos 2 :
      0 < ∏ p ∈ between Y Z, p^2)
  dsimp only
  rw [kept_dilation (modpos Y 1) _ (between_pr Y Z),siftPeriod,factorQ,approxC]
  rw [numerator_eq (modpos Y 1)]
  push_cast
  field_simp

theorem product_lower {Y Z : ℕ} (hy : 0 < Y) (hz : 0 < Z) :
    (approxC Y:ℝ)*(factorQ Y Z:ℝ) - 1/(2*(Z:ℝ)) ≤ C₁ := by
  obtain ⟨L,lim⟩ := core_converges
  have e : C₁ = L/2 := (least lim).csInf_eq
  let M := modulus Y 1
  let D := between Y Z
  have t : Tendsto (fun k => k*siftPeriod M D) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_right _ (sift_period_pos Y Z)) tendsto_id
  have g : 2*(approxC Y:ℝ)*(factorQ Y Z:ℝ) - 1/(Z:ℝ) ≤ L := by
    apply ge_of_tendsto (lim.comp t)
    filter_upwards [eventually_gt_atTop (0:ℕ)] with k hk
    let n := k*siftPeriod M D
    have hn : (0:ℝ) < n := by exact_mod_cast Nat.mul_pos hk (sift_period_pos Y Z)
    have hZ : (0:ℝ) < Z := by exact_mod_cast hz
    have a : (kept M D n:ℝ) ≤ F (Icc 1 n) + ((largeLoss Z n).card:ℝ) := by
      exact_mod_cast kept_lower hy Z n
    have b : ((largeLoss Z n).card:ℝ)*Z ≤ n := by exact_mod_cast large_bound Z n hz
    rw [← kept_ratio hk Y Z]
    change (kept M D n:ℝ)/n - 1/(Z:ℝ) ≤ (F (Icc 1 n):ℝ)/n
    field_simp
    linarith [mul_le_mul_of_nonneg_right a hZ.le]
  rw [e,show 1/(2*(Z:ℝ)) = 1/Z/2 by ring]
  linarith

end
end First
