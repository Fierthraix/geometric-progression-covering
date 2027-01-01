import Cap
namespace First
open Finset ReverseCover
noncomputable section
open scoped Classical

def sift (M : ℕ) (D : Targets) (n : ℕ) :=
  (rough M n).filter fun t => ∀ p ∈ D, ¬p^2 ∣ t

def kept (M : ℕ) (D : Targets) (n : ℕ) :=
  ∑ t ∈ sift M D n, localBill M (n/t)

theorem sift_spec {M n t : ℕ} {D : Targets} :
    t ∈ sift M D n ↔ 0 < t ∧ t ≤ n ∧ t.Coprime M ∧ ∀ p ∈ D, ¬p^2 ∣ t := by
  simp only [sift,rough,mem_filter,mem_Icc,and_assoc,Nat.lt_iff_add_one_le,zero_add]

theorem kept_insert {M p : ℕ} {D : Targets} (hp : p.Prime) (pm : p.Coprime M)
    (pd : p ∉ D) (pr : ∀ q ∈ D, Nat.Prime q) (n : ℕ) :
    kept M (insert p D) n + kept M D (n/p^2) = kept M D n := by
  have a : sift M (insert p D) n = (sift M D n).filter fun t => ¬p^2 ∣ t := by
    ext t
    simp only [mem_filter,sift_spec,forall_mem_insert]
    tauto
  have pos := pow_pos hp.pos 2
  have b : kept M D (n/p^2) =
      ∑ t ∈ (sift M D n).filter (fun t => p^2 ∣ t), localBill M (n/t) := by
    refine sum_bij' (fun t _ => p^2*t) (fun u _ => u/p^2) ?_ ?_ ?_ ?_ ?_
    · intro t ht
      obtain ⟨a1,a2,a3,a4⟩ := sift_spec.mp ht
      refine mem_filter.mpr ⟨sift_spec.mpr ⟨mul_pos pos a1,?_,(pm.pow_left _).mul_left a3,?_⟩,
        dvd_mul_right _ _⟩
      · rw [mul_comm]
        exact (Nat.le_div_iff_mul_le pos).mp a2
      · intro q hq d
        have c := (Nat.coprime_primes (pr q hq) hp).mpr (by rintro rfl; contradiction)
        exact a4 q hq (((c.pow_left 2).pow_right 2).dvd_of_dvd_mul_left d)
    · intro u hu
      obtain ⟨h,d⟩ := mem_filter.mp hu
      obtain ⟨b1,b2,b3,b4⟩ := sift_spec.mp h
      have dv : u/p^2 ∣ u := Nat.div_dvd_of_dvd d
      exact sift_spec.mpr ⟨Nat.div_pos (Nat.le_of_dvd b1 d) pos,Nat.div_le_div_right b2,
        b3.of_dvd_left dv,fun q hq h => b4 q hq (h.trans dv)⟩
    · exact fun t _ => Nat.mul_div_cancel_left _ pos
    · exact fun u hu => Nat.mul_div_cancel' (mem_filter.mp hu).2
    · intro t _
      rw [Nat.div_div_eq_div_mul]
  rw [kept,a,b,add_comm,sum_filter_add_sum_filter_not]
  rfl

def siftPeriod (M : ℕ) (D : Targets) := (M*M)*(∏ p ∈ D, p^2)

theorem kept_dilation {M : ℕ} (hm : 0 < M) (D : Targets)
    (pr : ∀ q ∈ D, Nat.Prime q ∧ q.Coprime M) (k : ℕ) :
    kept M D (k * siftPeriod M D) = k * model M (M*M) * ∏ p ∈ D, (p^2-1) := by
  induction D using Finset.induction_on generalizing k with
  | empty =>
    simp only [siftPeriod,prod_empty,mul_one,kept,sift,notMem_empty,false_implies,
      implies_true,filter_true_of_mem]
    exact dilation M k hm
  | @insert p D h ih =>
    obtain ⟨hp,hm'⟩ := pr p (mem_insert_self _ _)
    have ps := fun q hq => pr q (mem_insert_of_mem hq)
    have e := kept_insert hp hm' h (fun q hq => (ps q hq).1) (k * siftPeriod M (insert p D))
    have w : k * siftPeriod M (insert p D) = p^2*(k*siftPeriod M D) := by
      rw [siftPeriod,siftPeriod,prod_insert h]
      ring
    rw [show k * siftPeriod M (insert p D) / p^2 = k*siftPeriod M D by
      rw [w,Nat.mul_div_cancel_left _ (pow_pos hp.pos _)],
      show k * siftPeriod M (insert p D) = (k*p^2)*siftPeriod M D by rw [w]; ring,
      ih ps k,ih ps (k*p^2)] at e
    rw [w,show p^2*(k*siftPeriod M D) = (k*p^2)*siftPeriod M D by ring,prod_insert h]
    apply Nat.add_right_cancel
      (m := k * model M (M*M) * ∏ q ∈ D, (q^2-1))
    rw [e]
    have pos := pow_pos hp.pos 2
    generalize he : p^2 = x at *
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    rw [Nat.succ_sub_one,Nat.succ_eq_add_one]
    ring

end
end First
