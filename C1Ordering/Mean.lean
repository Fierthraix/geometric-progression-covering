import Remaining
namespace First.Ordering
open Finset Filter Spectrum
noncomputable section

theorem reciprocal_sum {R : ℕ} (r : 0 < R) (U : ℕ) (T : Targets) (s : T ⊆ Ioc R U)
    {W : ℝ} (w : 0 < W) :
    mass T ≤ W/R + U/W := by
  have sums : ∑ p ∈ T, (1:ℝ)/(p:ℝ)^2 ≤ 1/R :=
    (sum_le_sum_of_subset_of_nonneg s (fun _ _ _ => by positivity)).trans (telescope r U)
  have card : (T.card:ℝ) ≤ U := by
    exact_mod_cast (card_le_card s).trans (by rw [Nat.card_Ioc]; omega : (Ioc R U).card ≤ U)
  have l (p) (hp : p ∈ T) : 1/(p:ℝ) ≤ W*(1/(p:ℝ)^2)+1/W := by
    have h := r.trans (mem_Ioc.mp (s hp)).1
    field_simp
    nlinarith [sq_nonneg (W-p)]
  refine (sum_le_sum l).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,← mul_div_assoc, mul_one,
    div_eq_mul_one_div W]
  exact add_le_add (mul_le_mul_of_nonneg_left sums w.le) (div_le_div_of_nonneg_right card w.le)

theorem single_mean {a b N p : ℕ} (hp : 0 < p) (c : p.Coprime b) :
    ∑ t ∈ range N, (if p ∣ a+b*t then (1:ℝ)/p else 0) ≤
      N*(1/(p:ℝ)^2) + 1/p := by
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have v : (↑(N/p):ℝ)*(p:ℝ) ≤ N := by exact_mod_cast Nat.div_mul_le_self N p
  have q : ((hits a b N p).card:ℝ) ≤ ↑(N/p:ℕ)+ (1:ℝ) := by exact_mod_cast hits_bound c a N
  refine (mul_le_mul_of_nonneg_right q (by positivity : 0 ≤ 1/(p:ℝ))).trans ?_
  field_simp
  linarith

theorem exposure_sum {R : ℕ} (r : 0 < R) (a b N : ℕ) :
    ∑ t ∈ range N, exposure R a b t ≤
      (N:ℝ)*(1/R) + (R*((b:ℝ)+1))/R + (a+b*(N:ℝ))/(R*((b:ℝ)+1)) := by
  let T := (Ioc R (a+b*N)).filter (fun p => p.Coprime b)
  have s : T ⊆ Ioc R (a+b*N) := filter_subset _ _
  have f (t) (ht : t ∈ range N) : exposure R a b t ≤
      ∑ p ∈ T, (if p ∣ a+b*t then (1:ℝ)/p else 0) := by
    unfold exposure mass
    rw [← sum_filter (fun p => p ∣ a+b*t) (fun p => (1:ℝ)/p)]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro p hp
    obtain ⟨m,l,c⟩ := mem_filter.mp hp
    have h := (Nat.le_of_mem_primeFactors m).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left b (mem_range.mp ht).le) _)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨l,h⟩,c⟩,Nat.dvd_of_mem_primeFactors m⟩
  refine (sum_le_sum f).trans ?_
  rw [sum_comm]
  refine (sum_le_sum (fun p hp => single_mean (a:=a) (N:=N)
    (r.trans (mem_Ioc.mp (s hp)).1) (mem_filter.mp hp).2)).trans ?_
  rw [sum_add_distrib,← mul_sum,add_assoc]
  have u := reciprocal_sum r _ T s (by positivity : (0:ℝ) < R*((b:ℝ)+1))
  push_cast at u
  exact add_le_add (mul_le_mul_of_nonneg_left
    ((sum_le_sum_of_subset_of_nonneg s (fun _ _ _ => by positivity)).trans (telescope r _))
    (Nat.cast_nonneg _)) u

theorem average {R : ℕ} (r : 0 < R) (a b : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∑ t ∈ range N, exposure R a b t ≤ 3*N/(R:ℝ) := by
  filter_upwards [eventually_ge_atTop (R*(b+1)+a)] with N hn
  have h : (R:ℝ)*(b+1)+a ≤ N := by exact_mod_cast hn
  refine (exposure_sum r a b N).trans ?_
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ b+1),
    Nat.cast_nonneg (α:=ℝ) N, mul_nonneg (Nat.cast_nonneg (α:=ℝ) a) (Nat.cast_nonneg (α:=ℝ) b)]

end
end First.Ordering
