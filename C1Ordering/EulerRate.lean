import Endpoint
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Data.Nat.ChineseRemainder

namespace First.Ordering
open Finset Spectrum Filter
noncomputable section

def rich (R : ℕ) (S : Targets) := ∀ p ∈ S, R < p ∧ Nat.Prime p
def fee (S : Targets) := ∏ p ∈ S, (1-1/(p:ℝ))
def mass (S : Targets) := ∑ p ∈ S, (1:ℝ)/p

variable {S T : Targets} {R : ℕ}

theorem unit_cost {p : ℕ} (h : p.Prime) : 0 < 1-1/(p:ℝ) := by
  have a : (1:ℝ) < p := by exact_mod_cast h.one_lt
  exact sub_pos.mpr ((div_lt_iff₀ (by linarith : (0:ℝ)<p)).mpr (by rw [one_mul]; exact a))

theorem fee_pos (h : rich R S) : 0 < fee S :=
  prod_pos fun p hp => unit_cost (h p hp).2

theorem fee_antitone (h : rich R T) (s : S ⊆ T) : fee T ≤ fee S := by
  have a : fee (T \ S) ≤ 1 := prod_le_one₀ (fun p hp =>
    (unit_cost (h p (mem_sdiff.mp hp).1).2).le) (fun p _ => sub_le_self _ (by positivity))
  have l : 0 < fee S := fee_pos (R:=R) fun p hp => h _ (s hp)
  exact (show fee T = fee (T \ S)*fee S from (prod_sdiff s).symm).trans_le
    (mul_le_of_le_one_left l.le a)

theorem fee_mass (h : rich R S) :
    1 - mass S ≤ fee S ∧ (1 + mass S)*fee S ≤ 1 := by
  induction S using Finset.induction_on with
  | empty => simp [mass,fee]
  | @insert p S u ih =>
    have g := h p (mem_insert_self _ _)
    have t : rich R S := fun _ hp => h _ (mem_insert_of_mem hp)
    obtain ⟨l,v⟩ := ih t
    have m : 0 ≤ mass S := by unfold mass; positivity
    have p0 := unit_cost g.2
    have w := fee_pos t
    rw [show mass (insert p S) = 1/(p:ℝ) + mass S from sum_insert u,
      show fee (insert p S) = (1-1/(p:ℝ))*fee S from prod_insert u]
    constructor
    · nlinarith only [mul_le_mul_of_nonneg_left l p0.le,
        mul_nonneg (by positivity : 0 ≤ 1/(p:ℝ)) m]
    have a : (1+(1/(p:ℝ)+mass S))*(1-1/(p:ℝ)) ≤ 1+mass S := by
      nlinarith only [sq_nonneg (1/(p:ℝ)),mul_nonneg (by positivity : 0 ≤ 1/(p:ℝ)) m]
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right a w.le).trans v

theorem fee_formula (n : ℕ) : (n.totient:ℝ) = n * fee n.primeFactors := by
  have w := congrArg (fun x : ℚ => (x:ℝ)) (Nat.totient_eq_mul_prod_factors n)
  simpa [fee,one_div] using w

theorem mass_unbounded (R : ℕ) (Y : ℝ) :
    ∃ S : Targets, rich R S ∧ Y < mass S := by
  by_contra! g
  apply not_summable_one_div_on_primes
  apply summable_of_sum_le (c:=Y + mass (range (R+1)))
    (fun i => Set.indicator_nonneg (fun _ _ => by positivity) _)
  intro T
  let V := T.filter Nat.Prime
  let A := V.filter fun p => R < p
  have h : rich R A := fun p hp =>
    ⟨(mem_filter.mp hp).2,(mem_filter.mp (mem_filter.mp hp).1).2⟩
  have s : V \ A ⊆ range (R+1) := by
    intro i hi
    obtain ⟨m,n⟩ := mem_sdiff.mp hi
    exact mem_range.mpr (Nat.lt_succ_of_le (le_of_not_gt (fun l => n (mem_filter.mpr ⟨m,l⟩))))
  have a : mass (V \ A) ≤ mass (range (R+1)) :=
    sum_le_sum_of_subset_of_nonneg s (fun _ _ _ => by positivity)
  simp only [Set.indicator,Set.mem_ofPred_eq,← sum_filter]
  change mass V ≤ _
  exact (show mass V = mass A + mass (V \ A) from
    by unfold mass; rw [add_comm,sum_sdiff (show A ⊆ V from filter_subset _ _)]).trans_le (add_le_add (g A h) a)

theorem small_fee (R : ℕ) {Y : ℝ} (p : 0 < Y) :
    ∃ S : Targets, rich R S ∧ fee S < Y := by
  obtain ⟨S,h,g⟩ := mass_unbounded R (1/Y)
  have a := (div_lt_iff₀ p).mp g
  have f := fee_pos h
  refine ⟨S,h,?_⟩
  have m : 0 ≤ mass S := by unfold mass; positivity
  apply lt_of_mul_lt_mul_left _ (by linarith : (0:ℝ) ≤ 1+mass S)
  linarith [(fee_mass h).2]

end
end First.Ordering
