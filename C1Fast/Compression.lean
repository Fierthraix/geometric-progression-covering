import Statement
namespace First
open Finset
noncomputable section

theorem phi_count (M : ℕ) : (rough M M).card = M.totient := by
  rw [Nat.totient_eq_card_coprime]
  refine card_bij' (fun i _ => M-i) (fun i _ => M-i) ?_ ?_ ?_ ?_
  · intro i hi
    obtain ⟨h,c⟩ := mem_filter.mp hi
    obtain ⟨l,r⟩ := mem_Icc.mp h
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),(Nat.coprime_self_sub_right r).mpr c.symm⟩
  · intro i hi
    obtain ⟨h,c⟩ := mem_filter.mp hi
    have r := mem_range.mp h
    exact mem_filter.mpr ⟨mem_Icc.mpr (by omega),(Nat.coprime_self_sub_left r.le).mpr c.symm⟩
  · intro i hi
    exact Nat.sub_sub_self (mem_Icc.mp (mem_filter.mp hi).1).2
  · intro i hi
    exact Nat.sub_sub_self (mem_range.mp (mem_filter.mp hi).1).le

theorem sum_jump {M : ℕ} (hm : 0 < M) (f : ℕ → ℕ) :
    (∑ i ∈ range M, f (i+1)*jump M i) = ∑ s ∈ M.divisors, f s*jump M (s-1) := by
  let U := (range M).filter fun i => i+1 ∣ M
  have e : ∑ i ∈ U, f (i+1)*jump M i = ∑ i ∈ range M, f (i+1)*jump M i := by
    apply sum_subset (filter_subset _ _)
    intro i hi h
    have z : ¬ i+1 ∣ M := fun d => h (mem_filter.mpr ⟨hi,d⟩)
    simp [jump_support z]
  rw [← e]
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
    simp

theorem numerator_compressed {M : ℕ} (hm : 0 < M) :
    numerator M = M.totient * ∑ s ∈ M.divisors, (M/s)*jump M (s-1) := by
  rw [numerator_eq hm,model_sum _ _ hm,sum_jump hm (fun s => (rough M (M*M/s)).card),mul_sum]
  apply sum_congr rfl
  intro s hs
  have d := (Nat.mem_divisors.mp hs).1
  rw [Nat.mul_div_assoc M d,mul_comm M (M/s),rough_period,phi_count]
  ring

def divisorValue (M : ℕ) : ℚ :=
  (M.totient:ℚ)/(2*M) * ∑ s ∈ M.divisors, (jump M (s-1):ℚ)/s

theorem compressed (Y : ℕ) : approxC Y = divisorValue (modulus Y 1) := by
  let M := modulus Y 1
  have hm : 0 < M := modpos Y 1
  have h : (0:ℚ) < M := by exact_mod_cast hm
  change (numerator M:ℚ)/(2*((M:ℚ)*M)) = divisorValue M
  rw [numerator_compressed hm,divisorValue,Nat.cast_mul,Nat.cast_sum,mul_sum,sum_div,mul_sum]
  apply sum_congr rfl
  intro s hs
  have p : (0:ℚ) < s := by exact_mod_cast Nat.pos_of_mem_divisors hs
  rw [Nat.cast_mul,Nat.cast_div (Nat.mem_divisors.mp hs).1 p.ne']
  field_simp

theorem divisor_error (Y : ℕ) (h : 0 < Y) :
    |ReverseCover.C₁ - (divisorValue (modulus Y 1):ℝ)| ≤ 1/(2*(Y:ℝ)) := by
  rw [← compressed]
  exact executable_estimate Y h

end
end First
