import Fibres
namespace First
open Finset
noncomputable section

def jump (M i : ℕ) := localBill M (i+1) - localBill M i

theorem bill_mono (M : ℕ) : Monotone (localBill M) := by
  intro m n h
  exact mono (filter_subset_filter _ (Icc_subset_Icc_right h))

theorem jump_support {M i : ℕ} (h : ¬ i+1 ∣ M) : jump M i = 0 := by
  have e : localSet M (i+1) = localSet M i := by
    ext x
    simp only [localSet,mem_filter,mem_Icc]
    by_cases g : x = i+1
    · simp [g,h]
    omega
  simp [jump,localBill,e]

theorem local_sum (M r : ℕ) (hm : 0 < M) :
    localBill M r = ∑ i ∈ range M, if i+1 ≤ r then jump M i else 0 := by
  rw [← sum_filter]
  have eq : (range M).filter (fun i => i+1 ≤ r) = range (min M r) := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  have g : localSet M (min M r) = localSet M r := by
    ext x
    simp only [localSet,mem_filter,mem_Icc]
    exact ⟨fun ⟨⟨u,v⟩,d⟩ => ⟨⟨u,v.trans (min_le_right _ _)⟩,d⟩,
      fun ⟨⟨u,v⟩,d⟩ => ⟨⟨u,le_min (Nat.le_of_dvd hm d) v⟩,d⟩⟩
  have z : localBill M 0 = 0 := by simp [localBill,localSet]
  unfold jump
  rw [eq,sum_range_tsub (bill_mono M),z,Nat.sub_zero]
  exact congrArg F g.symm

theorem model_sum (M n : ℕ) (hm : 0 < M) :
    model M n = ∑ i ∈ range M, (rough M (n/(i+1))).card * jump M i := by
  unfold model
  simp_rw [fun r => local_sum M r hm]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← sum_filter,sum_const,smul_eq_mul]
  have e : (rough M n).filter (fun t => i+1 ≤ n/t) = rough M (n/(i+1)) := by
    ext t
    simp only [rough,mem_filter,mem_Icc]
    constructor
    · rintro ⟨⟨⟨ht,_⟩,ct⟩,u⟩
      exact ⟨⟨ht,(Nat.le_div_iff_mul_le (by omega)).mpr
        (by rw [mul_comm]; exact (Nat.le_div_iff_mul_le ht).mp u)⟩,ct⟩
    · rintro ⟨⟨ht,u⟩,ct⟩
      exact ⟨⟨⟨ht,u.trans (Nat.div_le_self _ _)⟩,ct⟩,(Nat.le_div_iff_mul_le ht).mpr
        (by rw [mul_comm]; exact (Nat.le_div_iff_mul_le (by omega : 0 < i+1)).mp u)⟩
  rw [e]

theorem rough_sum (M n : ℕ) :
    (rough M n).card = ∑ i ∈ range n, if (i+1).Coprime M then 1 else 0 := by
  rw [sum_boole,Nat.cast_id]
  refine card_bij' (fun i _ => i-1) (fun i _ => i+1) ?_ ?_ ?_ ?_
  · intro i hi
    obtain ⟨h,c⟩ := mem_filter.mp hi
    obtain ⟨l,r⟩ := mem_Icc.mp h
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),by rwa [Nat.sub_add_cancel l]⟩
  · intro i hi
    obtain ⟨h,c⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,mem_range.mp h⟩,c⟩
  · exact fun i hi => Nat.sub_add_cancel (mem_Icc.mp (mem_filter.mp hi).1).1
  · exact fun i _ => Nat.add_sub_cancel i 1

theorem rough_period (M k : ℕ) :
    (rough M (k*M)).card = k*(rough M M).card := by
  induction k with
  | zero => simp [rough_sum]
  | succ k ih =>
    rw [Nat.succ_mul,Nat.succ_mul,← ih,rough_sum,rough_sum M (k*M),rough_sum M M,sum_range_add]
    congr 1
    apply sum_congr rfl
    intro i _
    simp only [show k*M+i+1 = (i+1)+k*M by omega,Nat.coprime_add_mul_right_left]

theorem dilation (M k : ℕ) (hm : 0 < M) :
    model M (k*(M*M)) = k*model M (M*M) := by
  rw [model_sum _ _ hm,model_sum _ _ hm,mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases d : i+1 ∣ M
  · have w : M*M/(i+1) = M/(i+1)*M := by
      rw [Nat.mul_div_assoc M d,mul_comm]
    rw [Nat.mul_div_assoc k (dvd_mul_of_dvd_left d M),w,← mul_assoc k (M/(i+1)),
      rough_period,rough_period]
    ring
  · simp [jump_support d]

theorem model_mono (M : ℕ) : Monotone (model M) := by
  intro m n h
  have s : rough M m ⊆ rough M n := filter_subset_filter _ (Icc_subset_Icc_right h)
  exact (sum_le_sum (s := rough M m) (fun t _ => bill_mono M (Nat.div_le_div_right h))).trans
    (sum_le_sum_of_subset s)

end
end First
