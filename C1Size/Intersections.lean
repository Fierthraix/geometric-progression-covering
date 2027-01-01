import PowerGaps
import Mathlib.FieldTheory.Minpoly.IsConjRoot

/-! The intersection bound, with no restriction on the algebraic degree. -/
namespace Progress
open Polynomial Complex

def AP (v d : ℝ) := Set.range fun i : ℕ => v+d*i
def GP (u q : ℝ) := Set.range fun i : ℕ => u*q^i

variable {u q v d : ℝ}

theorem ratios (hu : 0 < u) (hq : 1 < q) {i j k : ℕ} (ij : i < j) (ik : i < k)
    (a : u*q^i ∈ AP v d) (b : u*q^j ∈ AP v d) (c : u*q^k ∈ AP v d) :
    RationalGap q (j-i) (k-i) := by
  obtain ⟨r,ar⟩ := a
  obtain ⟨s,bs⟩ := b
  obtain ⟨t,ct⟩ := c
  have nr : (s:ℝ)-(r:ℝ) ≠ 0 := by
    intro h
    have h' := sub_eq_zero.mp h
    dsimp only at ar bs
    rw [h'] at bs
    exact (mul_lt_mul_of_pos_left (pow_lt_pow_right₀ hq ij) hu).ne (ar.symm.trans bs)
  have pos := zero_lt_one.trans hq
  have ej : q^i * q^(j-i) = q^j := by rw [← pow_add,Nat.add_sub_of_le ij.le]
  have ek : q^i * q^(k-i) = q^k := by rw [← pow_add,Nat.add_sub_of_le ik.le]
  refine ⟨((t:ℚ)-r)/(s-r),?_⟩
  push_cast
  field_simp
  apply mul_left_cancel₀ (mul_pos hu (pow_pos pos i)).ne'
  dsimp only at ar bs ct
  linear_combination (s-r:ℝ)*(u*ek-ct+ar) - (t-r:ℝ)*(u*ej-bs+ar)

theorem four (hu : 0 < u) (hq : 1 < q) {i j k l : ℕ}
    (ij : i < j) (jk : j < k) (kl : k < l)
    (a : u*q^i ∈ AP v d) (b : u*q^j ∈ AP v d)
    (c : u*q^k ∈ AP v d) (e : u*q^l ∈ AP v d) :
    ∃ r : ℚ, q^(j-i) = (r:ℝ) :=
  rational_power hq (by omega : 0 < j-i) (by omega : j-i < k-i)
    (ratios hu hq ij (by omega) a b c)
    (.inl ⟨l-i,by omega,ratios hu hq ij (by omega) a b e⟩)

theorem index_bound (hu : 0 < u) (hq : 1 < q) (irr : ¬ Radical q)
    (s : Finset ℕ) (mem : ∀ i ∈ s, u*q^i ∈ AP v d) : s.card ≤ 3 := by
  by_contra! bad
  let f := s.orderEmbOfFin rfl
  let i : Fin s.card := ⟨0,by omega⟩
  let j : Fin s.card := ⟨1,by omega⟩
  let k : Fin s.card := ⟨2,by omega⟩
  let l : Fin s.card := ⟨3,by omega⟩
  have ij : f i < f j := f.strictMono (by exact Nat.zero_lt_one)
  have jk : f j < f k := f.strictMono (by exact Nat.lt_succ_self 1)
  have kl : f k < f l := f.strictMono (by exact Nat.lt_succ_self 2)
  have a (x) := mem _ (s.orderEmbOfFin_mem rfl x)
  exact irr ⟨f j-f i, Nat.sub_pos_of_lt ij, four hu hq ij jk kl (a i) (a j) (a k) (a l)⟩

theorem intersection (hu : 0 < u) (hq : 1 < q) (irr : ¬ Radical q) (v d : ℝ) :
    (GP u q ∩ AP v d).encard ≤ 3 := by
  have b : {i : ℕ | u*q^i ∈ AP v d}.encard ≤ 3 := by
    by_contra! bad
    have p : ((4:ℕ):ENat) ≤ {i : ℕ | u*q^i ∈ AP v d}.encard := by
      exact Order.add_one_le_of_lt bad
    obtain ⟨f,h,hf⟩ := (Set.le_encard_iff_exists_fin_injective _ 4).mp p
    have bound := index_bound (v := v) (d := d) hu hq irr (Finset.univ.image f)
      (by intro i hi; obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi; exact h j)
    rw [Finset.card_image_of_injective _ hf] at bound
    simp at bound
  have s : GP u q ∩ AP v d ⊆ (fun i : ℕ => u*q^i) '' {i : ℕ | u*q^i ∈ AP v d} := by
    rintro _ ⟨⟨i,rfl⟩,h⟩
    exact ⟨i,h,rfl⟩
  exact (Set.encard_mono s).trans ((Set.encard_image_le _ _).trans b)

end Progress
