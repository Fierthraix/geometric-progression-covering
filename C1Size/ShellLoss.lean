import ShellCount
namespace First.Shell
open Finset
noncomputable section
open scoped Classical

def bounded (Y a x : ℕ) := ∀ p ∈ Icc 2 Y, ¬p^a ∣ x
def excess (Y a n : ℕ) := (Icc 1 n).filter (fun x => ¬ bounded Y a x)
def missed (Y a : ℕ) (D : Targets) (h n : ℕ) := omitted D h n ∪ excess Y a n
def keep (Y a : ℕ) (D : Targets) (h x : ℕ) := bounded Y a x ∧ ok D h x

theorem excess_bound (Y a n : ℕ) : ((excess Y a n).card:ℝ) ≤ n*((Y:ℝ)/2^a) := by
  let f := fun p : ℕ => multiples n (p^a)
  have s : excess Y a n ⊆ (Icc 2 Y).biUnion f := by
    intro x hx
    obtain ⟨g,b⟩ := mem_filter.mp hx
    unfold bounded at b
    push Not at b
    obtain ⟨p,h,d⟩ := b
    exact mem_biUnion.mpr ⟨p,h,member (mem_Icc.mp g).1 (mem_Icc.mp g).2 d⟩
  have b (p) (hp : p ∈ Icc 2 Y) : (f p).card ≤ n/2^a := (size _ _).trans
    (Nat.div_le_div_left (Nat.pow_le_pow_left (mem_Icc.mp hp).1 _) (by positivity))
  have e : (excess Y a n).card ≤ Y*(n/2^a) := by
    refine (card_le_card s).trans (card_biUnion_le.trans ((sum_le_sum b).trans ?_))
    rw [sum_const,smul_eq_mul,Nat.card_Icc]
    exact Nat.mul_le_mul_right _ (by omega)
  refine (Nat.cast_le.mpr e).trans ?_
  rw [Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_left Nat.cast_div_le (Nat.cast_nonneg Y)).trans_eq
    (by push_cast; ring)

theorem missed_bound {D : Targets} (pr : ∀ p ∈ D, Nat.Prime p) (Y a k n : ℕ) :
    ((missed Y a D (k+1) n).card:ℝ) ≤ n*(mass D^k*squares D + Y/2^a) := by
  refine (Nat.cast_le.mpr (card_union_le _ _)).trans ?_
  rw [Nat.cast_add,mul_add,← mul_assoc]
  exact add_le_add (omitted_bound pr k n) (excess_bound Y a n)

theorem missed_multiple {Y a h n x t : ℕ} {D : Targets} (xt : 0 < t*x) (le : t*x ≤ n)
    (b : ¬keep Y a D h x) : t*x ∈ missed Y a D h n := by
  have hx := Nat.pos_of_dvd_of_pos (dvd_mul_left _ _) xt
  have ht := Nat.pos_of_dvd_of_pos (dvd_mul_right _ _) xt
  have s := mem_Icc.mpr (show 1 ≤ t*x ∧ t*x ≤ n from ⟨xt,le⟩)
  by_cases bd : bounded Y a x
  · have u : ¬ok D h x := fun e => b ⟨bd,e⟩
    unfold ok at u
    push Not at u
    obtain ⟨d,p,hp,e⟩ := u hx
    apply mem_union_left
    refine mem_filter.mpr ⟨s,fun z => ?_⟩
    have m : h < degree D (t*x) := by rw [degree_mul ht hx]; omega
    have z' := z.2 m p hp
    rw [Nat.factorization_mul ht.ne' hx.ne',Finsupp.add_apply] at z'
    omega
  · apply mem_union_right
    exact mem_filter.mpr ⟨s,fun l => bd fun p hp dv => l p hp (dvd_mul_of_dvd_right dv _)⟩

def localMiss (Y a : ℕ) (D : Targets) (h : ℕ) (S : Targets) :=
  S.filter fun x => ¬keep Y a D h x

theorem total_miss {M : ℕ} (hm : 0 < M) (Y a : ℕ) (D : Targets) (h n : ℕ) :
    (∑ t ∈ rough M n, (localMiss Y a D h (localSet M (n/t))).card) ≤ (missed Y a D h n).card := by
  let B := missed Y a D h n
  have aux (t) (ht : t ∈ rough M n) :
      (localMiss Y a D h (localSet M (n/t))).card ≤ (fibre (part M) t B).card := by
    obtain ⟨w,c⟩ := mem_filter.mp ht
    have pt : 0 < t := (mem_Icc.mp w).1
    refine card_le_card_of_injOn (t * ·) ?_ ?_
    · intro x hx
      obtain ⟨b,bad⟩ := mem_filter.mp hx
      obtain ⟨r,d⟩ := mem_filter.mp b
      obtain ⟨px,u⟩ := mem_Icc.mp r
      have l := (Nat.le_div_iff_mul_le pt).mp u
      rw [mul_comm] at l
      exact mem_filter.mpr ⟨missed_multiple (mul_pos pt px) l bad,part_eq hm c d⟩
    · exact fun _ _ _ _ e => mul_left_cancel₀ pt.ne' e
  apply (sum_le_sum aux).trans
  unfold fibre
  rw [sum_card_fiberwise_eq_card_filter]
  exact card_filter_le _ _

end
end First.Shell
