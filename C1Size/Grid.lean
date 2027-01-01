import RowBound
namespace First.Grid
open Finset Progress

def grid (p q : ℕ) (I : Targets) (L : ℕ → ℕ) :=
  I.biUnion fun j => (range (L j)).image (fun i => p^i * q^j)

theorem rows_grid {p q : ℕ} (hp : 1 < p) (hq : q.Prime) (ne : ¬ q ∣ p)
    (I : Targets) (L : ℕ → ℕ) (j : ℕ) (hj : j ∈ I) :
    rows q (grid p q I L) j = L j := by
  have lv (i j : ℕ) : lev q (p^i*q^j) = j := by
    simp only [lev, Nat.factorization_mul (pow_ne_zero i (by omega : p ≠ 0))
      (pow_ne_zero j hq.ne_zero), Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply,
      Nat.factorization_eq_zero_of_not_dvd ne, hq.factorization_self, smul_eq_mul]
    simp
  have e : fibre (lev q) j (grid p q I L) = (range (L j)).image (fun i => p^i * q^j) := by
    ext x
    constructor
    · intro h
      obtain ⟨a,b⟩ := mem_filter.mp h
      obtain ⟨t,_,c⟩ := mem_biUnion.mp a
      obtain ⟨i,hi,rfl⟩ := mem_image.mp c
      rw [lv] at b
      subst t
      exact mem_image.mpr ⟨i,hi,rfl⟩
    · intro h
      refine mem_filter.mpr ⟨mem_biUnion.mpr ⟨j,hj,h⟩,?_⟩
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact lv _ _
  unfold rows
  rw [e,card_image_of_injective,card_range]
  intro a b h
  exact Nat.pow_right_injective hp (mul_right_cancel₀ (pow_ne_zero _ hq.ne_zero) h)

theorem line_cost {p q : ℕ} (hp : 1 < p) (hq : 1 < q) (j : ℕ) (J : Targets) :
    F (J.image (fun i => p^i * q^j)) ≤ 2 := by
  have a : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  apply cheap (Plan.line (pow_pos a j) (by exact_mod_cast hp : (1:ℝ) < p) ?_)
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  refine ⟨i,?_⟩
  simp [mul_comm]

theorem upper {p q : ℕ} (hp : 1 < p) (hq : 1 < q) (I : Targets) (L : ℕ → ℕ) (k : ℕ) :
    F (grid p q I L) ≤ bill I L k := by
  let C := fun i : ℕ => I.image (fun j => q^j*p^i)
  let R := fun j : ℕ => (Ico k (L j)).image (fun i => p^i*q^j)
  have incl : grid p q I L ⊆ ((range k).biUnion C ∪ I.biUnion R) := by
    intro x hx
    obtain ⟨j,hj,s⟩ := mem_biUnion.mp hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp s
    rcases lt_or_ge i k with h|h
    · exact mem_union_left _ (mem_biUnion.mpr
        ⟨i,mem_range.mpr h,mem_image.mpr ⟨j,hj,mul_comm _ _⟩⟩)
    · exact mem_union_right _ (mem_biUnion.mpr
        ⟨j,hj,mem_image.mpr ⟨i,mem_Ico.mpr ⟨h,mem_range.mp hi⟩,rfl⟩⟩)
  apply (mono incl).trans ((sub _ _).trans _)
  apply Nat.add_le_add
  · refine (multi _ C).trans ((sum_le_sum (fun i _ => line_cost hq hp i I)).trans ?_)
    simp [mul_comm]
  · refine (multi _ R).trans (sum_le_sum fun j _ => le_min (line_cost hp hq j _) ?_)
    refine (trivialF _).trans (card_image_le.trans ?_)
    rw [Nat.card_Ico]

def cost (I : Targets) (L : ℕ → ℕ) := (range (I.card+1)).inf'
  (nonempty_range_iff.mpr (by omega)) (bill I L)

theorem exact_cost {p q : ℕ} (hp : 1 < p) (hq : q.Prime) (ne : ¬ q ∣ p)
    (I : Targets) (L : ℕ → ℕ) : F (grid p q I L) = cost I L := by
  have h := upper hp hq.one_lt I L
  refine le_antisymm (le_inf' _ _ fun k _ => h k) ?_
  obtain ⟨k,hk⟩ := lower q I (grid p q I L)
  have he : bill I L k ≤ F (grid p q I L) := by
    refine le_trans (le_of_eq ?_) hk
    unfold bill
    congr 1
    exact sum_congr rfl fun i hi => by rw [rows_grid hp hq ne _ _ i hi]
  have z : 2*k ≤ 2*I.card := by
    refine (Nat.le_add_right _ _).trans (he.trans ((h 0).trans ?_))
    simp only [bill,mul_zero,zero_add]
    refine (sum_le_sum (fun i (_ : i ∈ I) => min_le_left 2 (L i - 0))).trans ?_
    simp [mul_comm]
  exact (inf'_le _ (mem_range.mpr (by omega : k < I.card+1))).trans he

end First.Grid

