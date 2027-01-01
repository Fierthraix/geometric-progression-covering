import Rate
namespace First
open Finset
noncomputable section

def prefixMass (M : ℕ) (W : Targets → ℚ) :=
  ∑ s ∈ M.divisors, (W (localSet M s) - W (localSet M (s-1))) / s

theorem prefix_expand {M : ℕ} (hm : 0 < M) (W : Targets → ℚ) :
    prefixMass M W = ∑ i ∈ range M,
      (W (localSet M (i+1)) - W (localSet M i)) / (i+1:ℕ) := by
  let U := (range M).filter fun i => i+1 ∣ M
  let f := fun i : ℕ => (W (localSet M (i+1)) - W (localSet M i)) / (i+1:ℕ)
  have e : ∑ i ∈ U, f i = ∑ i ∈ range M, f i := by
    apply sum_subset (filter_subset _ _)
    intro i hi h
    have z : ¬ i+1 ∣ M := fun d => h (mem_filter.mpr ⟨hi,d⟩)
    have v : localSet M (i+1) = localSet M i := by
      ext x
      simp only [localSet,mem_filter,mem_Icc]
      by_cases g : x = i+1
      · simp [g,z]
      omega
    simp [f,v]
  refine Eq.symm (e.symm.trans ?_)
  refine sum_bij' (fun i _ => i+1) (fun s _ => s-1) ?_ ?_ ?_ ?_ ?_
  · exact fun i hi => Nat.mem_divisors.mpr ⟨(mem_filter.mp hi).2,hm.ne'⟩
  · intro s hs
    have d := (Nat.mem_divisors.mp hs).1
    have p := Nat.pos_of_mem_divisors hs
    have u := Nat.le_of_dvd hm d
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),by rwa [Nat.sub_add_cancel p]⟩
  · exact fun i _ => Nat.add_sub_cancel _ _
  · exact fun s hs => Nat.sub_add_cancel (Nat.pos_of_mem_divisors hs)
  · intro i _
    simp [f]

theorem partial_sum_positive (d : ℕ → ℚ) (z : d 0 = 0)
    (h : ∀ i : ℕ, 0 ≤ d i) (n : ℕ) :
    d n / n ≤ ∑ i ∈ range n, (d (i+1) - d i) / (i+1:ℕ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : d n / (n+1:ℕ) ≤ d n / n := by
      rcases Nat.eq_zero_or_pos n with rfl|p
      · simp [z]
      · exact div_le_div_of_nonneg_left (h _) (by positivity) (by exact_mod_cast Nat.le_succ n)
    rw [sum_range_succ,sub_div]
    linarith

/-- Arbitrary interval estimates can be compared via differences. Neither
input needs to be monotone. The zero cost for the empty prefix is essential. -/
theorem prefix_order {M : ℕ} (hm : 0 < M) {U V : Targets → ℚ} (z : U ∅ = V ∅)
    (h : ∀ t, U (localSet M t) ≤ V (localSet M t)) : prefixMass M U ≤ prefixMass M V := by
  let d := fun i => V (localSet M i) - U (localSet M i)
  have g (i) : 0 ≤ d i := sub_nonneg.mpr (h i)
  have e : d 0 = 0 := by simp [d,localSet,z]
  have r := (div_nonneg (g M) (Nat.cast_nonneg M)).trans (partial_sum_positive d e g M)
  rw [prefix_expand hm,prefix_expand hm,← sub_nonneg,← sum_sub_distrib]
  refine le_trans r (le_of_eq (sum_congr rfl fun i _ => ?_))
  rw [← sub_div]
  unfold d
  ring

theorem prefix_exact (M : ℕ) :
    divisorValue M = (M.totient:ℚ)/(2*M) * prefixMass M (fun S => (F S:ℚ)) := by
  rw [divisorValue,prefixMass]
  congr 1
  apply sum_congr rfl
  intro s hs
  have h : 0 < s := Nat.pos_of_mem_divisors hs
  rw [jump,Nat.cast_sub (bill_mono _ (Nat.le_succ _)),Nat.succ_eq_add_one,Nat.sub_add_cancel h]
  rfl

theorem prefix_bracket (Y : ℕ) {U V : Targets → ℚ} (u : U ∅ = 0) (v : V ∅ = 0)
    (h : ∀ t, let S := localSet (modulus Y 1) t
              U S ≤ (F S:ℚ) ∧ (F S:ℚ) ≤ V S) :
    let M := modulus Y 1
    let r := (M.totient:ℚ)/(2*M)
    r * prefixMass M U ≤ approxC Y ∧ approxC Y ≤ r * prefixMass M V := by
  dsimp only
  rw [compressed,prefix_exact (modulus Y 1)]
  constructor
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact prefix_order (modpos Y 1) (by simp [u]) (fun t => (h t).1)
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact prefix_order (modpos Y 1) (by simp [v]) (fun t => (h t).2)

end
end First
