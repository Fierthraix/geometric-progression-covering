import Atoms
namespace First.Tiles
open Finset First.Compact

variable {S : Targets} {R : Set ℕ} {m n : ℕ}

theorem missing_power (t : Tile S) (c : Complement S R) (h : m ∈ atoms S) :
    ∃ j : ℕ, 0 < j ∧ m^j ∈ S ∧ m^(j+1) ∈ R := by
  classical
  have u := atom_gt h
  have pm := t.1 _ (atom_mem h)
  have g : ∃ k : ℕ, m^k ∉ S := by
    let N := S.sup id
    refine ⟨N,fun hx => ?_⟩
    have le : m^N ≤ N := le_sup (f:=id) hx
    exact (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left u N)).not_ge le
  let k := Nat.find g
  have ms : m^k ∉ S := Nat.find_spec g
  have all (i) (l : i < k) : m^i ∈ S := of_not_not (Nat.find_min g l)
  have kg : 1 < k := by
    by_contra! b
    rcases show k = 0 ∨ k = 1 by omega with w|w
    · rw [w,pow_zero] at ms
      exact ms t.2.1
    · rw [w,pow_one] at ms
      exact ms (atom_mem h)
  have gap : m^k ∈ R := by
    obtain ⟨r,hr,s,hs,e⟩ := c.1 (m^k) (pow_pos pm _)
    have ds : s ∣ m^k := e ▸ dvd_mul_left s r
    have ps := t.1 s hs
    obtain ⟨i,y,nd,f⟩ := Nat.exists_eq_pow_mul_and_not_dvd ps.ne' m u.ne'
    have mi : m^i ∣ s := ⟨y,f⟩
    have l := (Nat.pow_dvd_pow_iff_le_right u).mp (mi.trans ds)
    have il : i < k := by
      refine lt_of_le_of_ne l fun a => ?_
      rw [a] at mi
      exact ms ((Nat.dvd_antisymm ds mi) ▸ hs)
    have dy : y ∣ m^k := (show y ∣ s by rw [f]; exact dvd_mul_left _ _).trans ds
    have yr : y ∈ R := by
      apply clear_mem t c (Nat.pos_of_dvd_of_pos dy (pow_pos pm _))
      intro b hb db
      by_cases w : b = m
      · exact nd (w ▸ db)
      have v := (coprime_atoms t hb h w).pow_right k
      exact (atom_gt hb).ne' (v.eq_one_of_dvd (db.trans dy))
    have z := (c.2 y yr _ (all i il) 1 (complement_one t c) _ hs
      (by rw [mul_comm y,← f,one_mul])).1
    rw [z,mul_one] at f
    rw [f] at e
    have v : r = m^(k-i) := by
      apply mul_right_cancel₀ (pow_pos pm i).ne'
      rw [e,← pow_add,Nat.sub_add_cancel l]
    by_cases w : i = 0
    · rw [w,pow_zero,mul_one] at e
      rwa [← e]
    have o := overlap t c (all (k-i) (by omega)) (v ▸ hr)
    exact (one_lt_pow₀ u (show k-i ≠ 0 by omega)).ne' o |>.elim
  exact ⟨k-1,by omega,all _ (by omega),by rwa [Nat.sub_add_cancel kg.le]⟩

theorem prim_pos_atoms (t : Tile S) {A : Targets} (s : A ⊆ atoms S) : 0 < prim A :=
  prod_pos (fun _ hx => t.1 _ (atom_mem (s hx)))

theorem atom_subproduct {A : Targets} (t : Tile S) (a : A ⊆ atoms S) {x : ℕ}
    (d : ∀ i ∈ A, i ∣ x) : prim A ∣ x := by
  induction A using Finset.induction_on with
  | empty => simp [prim]
  | @insert i A h ih =>
    have u : A ⊆ atoms S := (subset_insert _ _).trans a
    have v := a (mem_insert_self _ _)
    have c : i.Coprime (prim A) := Nat.Coprime.prod_right
      (fun q hq => coprime_atoms t v (u hq) (by rintro rfl; contradiction))
    rw [prim,prod_insert h]
    exact c.mul_dvd_of_dvd_of_dvd (d i (mem_insert_self _ _))
      (ih u (fun q hq => d q (mem_insert_of_mem hq)))

end First.Tiles
