import SupportBest
namespace First.Tiles
open Finset First.Compact

def atoms (S : Targets) :=
  S.filter fun m => 1 < m ∧ ∀ n ∈ S, 1 < n → n ∣ m → n = m

variable {S : Targets} {R : Set ℕ} {m n : ℕ}

theorem atom_gt (h : m ∈ atoms S) : 1 < m := (mem_filter.mp h).2.1

theorem atom_mem (h : m ∈ atoms S) : m ∈ S := (mem_filter.mp h).1

theorem atom_exists (h : m ∈ S) (p : 1 < m) : ∃ b ∈ atoms S, b ∣ m := by
  let A := S.filter fun x => 1 < x ∧ x ∣ m
  have a : A.Nonempty := ⟨m,mem_filter.mpr ⟨h,p,dvd_refl _⟩⟩
  let b := A.min' a
  have u : b ∈ A := A.min'_mem _
  obtain ⟨v,r,d⟩ := mem_filter.mp u
  refine ⟨b,mem_filter.mpr ⟨v,r,?_⟩,d⟩
  intro i hi pi e
  exact le_antisymm (Nat.le_of_dvd (by omega) e) (A.min'_le _ (mem_filter.mpr ⟨hi,pi,e.trans d⟩))

theorem clear_mem (t : Tile S) (c : Complement S R) (p : 0 < n)
    (h : ∀ b ∈ atoms S, ¬b ∣ n) : n ∈ R := by
  obtain ⟨r,hr,s,hs,e⟩ := c.1 n p
  by_cases a : s = 1
  · rw [a,mul_one] at e
    rwa [← e]
  have := t.1 s hs
  obtain ⟨b,m,d⟩ := atom_exists hs (by omega)
  exact (h _ m (d.trans (by rw [← e]; exact dvd_mul_left _ _))).elim

theorem complement_one (t : Tile S) (c : Complement S R) : 1 ∈ R :=
  clear_mem t c one_pos (fun _ h d => (atom_gt h).not_ge (Nat.le_of_dvd one_pos d))

theorem overlap (t : Tile S) (c : Complement S R) (a : n ∈ S) (b : n ∈ R) : n = 1 :=
  (c.2 n b 1 t.2.1 1 (complement_one t c) n a (by simp)).1

theorem proper_free (t : Tile S) (c : Complement S R) (h : m ∈ atoms S)
    (p : 0 < n) (d : n ∣ m) (l : n < m) : n ∈ R := by
  apply clear_mem t c p
  intro b hb db
  have e := (mem_filter.mp h).2.2 b (atom_mem hb) (atom_gt hb) (db.trans d)
  exact l.not_ge (e ▸ Nat.le_of_dvd p db)

theorem coprime_atoms (t : Tile S) (h : m ∈ atoms S) (g : n ∈ atoms S)
    (ne : m ≠ n) : m.Coprime n := by
  obtain ⟨R,c⟩ := t.2.2
  have a := t.1 m (atom_mem h)
  have b := t.1 n (atom_mem g)
  let d := m.gcd n
  have dp : 0 < d := Nat.gcd_pos_of_pos_left _ a
  have dm : d ∣ m := Nat.gcd_dvd_left _ _
  have dn : d ∣ n := Nat.gcd_dvd_right _ _
  by_contra l
  have u : 1 < d := by
    change d ≠ 1 at l
    omega
  have x := proper_free t c h (Nat.div_pos (Nat.le_of_dvd a dm) dp)
    (Nat.div_dvd_of_dvd dm) (Nat.div_lt_self a u)
  have y := proper_free t c g (Nat.div_pos (Nat.le_of_dvd b dn) dp)
    (Nat.div_dvd_of_dvd dn) (Nat.div_lt_self b u)
  have e : n/d*m = m/d*n := by
    apply mul_left_cancel₀ dp.ne'
    rw [← mul_assoc,Nat.mul_div_cancel' dn,← mul_assoc,Nat.mul_div_cancel' dm,mul_comm]
  exact ne (c.2 _ y m (atom_mem h) _ x n (atom_mem g) e).2

theorem divides_atom_product (t : Tile S) {A : Targets} (s : A ⊆ atoms S)
    (h : m ∈ atoms S) : m ∣ prim A ↔ m ∈ A := by
  constructor
  · intro d
    by_contra n
    have e : m.Coprime (prim A) := Nat.Coprime.prod_right
      (fun i hi => coprime_atoms t h (s hi) (by rintro rfl; contradiction))
    exact (atom_gt h).ne' (e.eq_one_of_dvd d)
  exact fun b => dvd_prod_of_mem (fun i => i) b

end First.Tiles

