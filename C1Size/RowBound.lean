import Compression
namespace First.Grid
open Finset Progress
noncomputable section

def lev (q x : ℕ) := x.factorization q

theorem constant_level {u r : ℝ} {x y z : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (xy : x ≠ y) (fx : (x:ℝ) ∈ GP u r) (fy : (y:ℝ) ∈ GP u r) (fz : (z:ℝ) ∈ GP u r)
    (q : ℕ) (e : lev q x = lev q y) : lev q z = lev q x := by
  obtain ⟨i,a⟩ := fx
  obtain ⟨j,b⟩ := fy
  obtain ⟨k,c⟩ := fz
  dsimp only at a b c
  have ij : i ≠ j := by rintro rfl; exact xy (by exact_mod_cast a.symm.trans b)
  have w : x^j*y^k*z^i = x^k*y^i*z^j := by
    have h : (x:ℝ)^j*(y:ℝ)^k*(z:ℝ)^i = (x:ℝ)^k*(y:ℝ)^i*(z:ℝ)^j := by
      rw [← a,← b,← c]
      simp only [mul_pow,← pow_mul]
      ring
    exact_mod_cast h
  have f := congrArg (fun m : ℕ => m.factorization q) w
  simp only [Nat.factorization_mul (mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hy))
    (pow_ne_zero _ hz), Nat.factorization_mul (pow_ne_zero _ hx) (pow_ne_zero _ hy),
    Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at f
  unfold lev at *
  rw [← e] at f
  have eq : (i:ℤ)-(j:ℤ) ≠ 0 := by omega
  apply Nat.cast_injective (R := ℤ)
  apply mul_left_cancel₀ eq
  zify at f
  linear_combination f

def bill (I : Targets) (L : ℕ → ℕ) (k : ℕ) :=
  2*k + ∑ i ∈ I, min 2 (L i - k)

def rows (q : ℕ) (S : Targets) (i : ℕ) := (fibre (lev q) i S).card

theorem line_bill (q : ℕ) (I S : Targets) {u r : ℝ} (hu : 0 < u) (hr : 1 < r)
    (g : On S u r) : ∃ k, bill I (rows q S) k ≤ 2 := by
  by_cases thin : ∀ i ∈ I, rows q S i ≤ 1
  · refine ⟨1,?_⟩
    have e : ∑ i ∈ I, min 2 (rows q S i - 1) = 0 :=
      sum_eq_zero (fun i hi => by have := thin i hi; omega)
    simp [bill,e]
  push Not at thin
  obtain ⟨i,hi,l⟩ := thin
  have d : ¬ (fibre (lev q) i S).card ≤ 1 := Nat.not_le.mpr l
  rw [card_le_one] at d
  push Not at d
  obtain ⟨x,hx,y,hy,ne⟩ := d
  obtain ⟨sx,vx⟩ := mem_filter.mp hx
  obtain ⟨sy,vy⟩ := mem_filter.mp hy
  have nz (z) (hz : z ∈ S) : z ≠ 0 := by
    obtain ⟨j,hj⟩ := g z hz
    have p := mul_pos hu (pow_pos (zero_lt_one.trans hr) j)
    dsimp only at hj
    rw [hj] at p
    exact (Nat.cast_pos.mp p).ne'
  refine ⟨0,?_⟩
  unfold bill
  rw [sum_eq_single_of_mem i hi]
  · omega
  intro j _ hji
  have e : fibre (lev q) j S = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨sz,vz⟩ := mem_filter.mp hz
    have t := constant_level (nz _ sx) (nz _ sy) (nz _ sz) ne
      (g _ sx) (g _ sy) (g _ sz) q (vx.trans vy.symm)
    exact hji (vz.symm.trans (t.trans vx))
  simp [rows,e]

/-- A one-dimensional lower bound applicable to arbitrary integer sets. -/
theorem lower (q : ℕ) (I S : Targets) : ∃ k, bill I (rows q S) k ≤ F S := by
  suffices ∀ T n, Plan T n → ∃ k, bill I (rows q T) k ≤ n from this _ _ (best S)
  intro T n h
  induction h with
  | points T =>
    refine ⟨0,?_⟩
    simp only [bill,mul_zero,zero_add,Nat.sub_zero]
    apply (sum_le_sum fun i _ => min_le_right 2 (rows q T i)).trans
    unfold rows fibre
    rw [sum_card_fiberwise_eq_card_filter]
    exact card_filter_le _ _
  | line a b g => exact line_bill q I _ a b g
  | @join A B m n _ _ ih jh =>
    obtain ⟨k,u⟩ := ih
    obtain ⟨l,v⟩ := jh
    refine ⟨k+l,le_trans ?_ (Nat.add_le_add u v)⟩
    unfold bill
    rw [add_add_add_comm (2*k),← sum_add_distrib,mul_add]
    apply Nat.add_le_add_left
    apply sum_le_sum
    intro i _
    have w : rows q (A ∪ B) i ≤ rows q A i + rows q B i := by
      unfold rows fibre
      rw [filter_union]
      exact card_union_le _ _
    omega

end
end First.Grid
