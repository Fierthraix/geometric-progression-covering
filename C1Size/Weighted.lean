import Branch
namespace First.Shell
open Finset

theorem divisor_steps {M : ℕ} (hm : 0 < M) (W : Targets → ℚ) (zero : W ∅ = 0) (n : ℕ) :
    W (localSet M n) = ∑ s ∈ M.divisors, if s ≤ n then
      W (localSet M s) - W (localSet M (s-1)) else 0 := by
  let f := fun i => W (localSet M i)
  let U := (range n).filter fun i => i+1 ∣ M
  have e : ∑ i ∈ U, (f (i+1)-f i) = ∑ i ∈ range n, (f (i+1)-f i) := by
    apply sum_subset (filter_subset _ _)
    intro i hi k
    have d : ¬i+1 ∣ M := fun b => k (mem_filter.mpr ⟨hi,b⟩)
    have t : localSet M (i+1) = localSet M i := by
      ext x
      simp only [localSet,mem_filter,mem_Icc]
      by_cases a : x = i+1
      · simp [a,d]
      omega
    simp [f,t]
  have z : f 0 = 0 := by simp [f,localSet,zero]
  rw [sum_range_sub f,z,sub_zero] at e
  apply e.symm.trans
  rw [← sum_filter]
  refine sum_bij' (fun i _ => i+1) (fun s _ => s-1) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    obtain ⟨u,d⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨d,hm.ne'⟩,mem_range.mp u⟩
  · intro s hs
    obtain ⟨u,b⟩ := mem_filter.mp hs
    have p := Nat.pos_of_mem_divisors u
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),by
      rw [Nat.sub_add_cancel p]; exact (Nat.mem_divisors.mp u).1⟩
  · exact fun i _ => Nat.add_sub_cancel _ _
  · exact fun s hs => Nat.sub_add_cancel (Nat.pos_of_mem_divisors (mem_filter.mp hs).1)
  · intro i _
    simp [f]

theorem weighted {M : ℕ} (hm : 0 < M) (W : Targets → ℚ) (zero : W ∅ = 0) :
    (∑ t ∈ rough M (M*M), W (localSet M (M*M/t)))/(2*((M:ℚ)*M)) =
      (M.totient:ℚ)/(2*M) * prefixMass M W := by
  have m : (0:ℚ) < M := by exact_mod_cast hm
  conv_lhs => lhs; arg 2; ext t; rw [divisor_steps hm W zero]
  rw [sum_comm,sum_div,prefixMass,mul_sum]
  apply sum_congr rfl
  intro s hs
  have d := (Nat.mem_divisors.mp hs).1
  have p := Nat.pos_of_mem_divisors hs
  have u : (0:ℚ) < s := by exact_mod_cast p
  have e : (rough M (M*M)).filter (fun t => s ≤ M*M/t) = rough M (M*M/s) := by
    ext t
    simp only [rough,mem_filter,mem_Icc]
    constructor
    · rintro ⟨⟨⟨ht,_⟩,ct⟩,v⟩
      exact ⟨⟨ht,(Nat.le_div_iff_mul_le p).mpr
        (by rw [mul_comm]; exact (Nat.le_div_iff_mul_le ht).mp v)⟩,ct⟩
    · rintro ⟨⟨ht,v⟩,ct⟩
      exact ⟨⟨⟨ht,v.trans (Nat.div_le_self _ _)⟩,ct⟩,(Nat.le_div_iff_mul_le ht).mpr
        (by rw [mul_comm]; exact (Nat.le_div_iff_mul_le p).mp v)⟩
  rw [← sum_filter,sum_const,nsmul_eq_mul,e,Nat.mul_div_assoc M d,mul_comm M (M/s),
    rough_period,phi_count,Nat.cast_mul,Nat.cast_div d u.ne']
  field_simp

end First.Shell
