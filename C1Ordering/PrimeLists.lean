import EulerRate
namespace First.Ordering
open Finset Spectrum Filter
noncomputable section

variable {R k : ℕ} {C : ℝ}

structure Lists (R k : ℕ) (C : ℝ) (P : ℕ → Targets) : Prop where
  prime : ∀ i < k, rich R (P i)
  apart : ∀ i j, i < j → j < k → Disjoint (P i) (P j)
  ratio : ∀ i j, i < j → j < k → C*fee (P j) < fee (P i)

def group (k : ℕ) (P : ℕ → Targets) := (range k).biUnion P

theorem Lists.all {P} (g : Lists R k C P) : rich R (group k P) := by
  intro p hp
  obtain ⟨i,hi,m⟩ := mem_biUnion.mp hp
  exact g.prime _ (mem_range.mp hi) _ m

theorem group_mem {P : ℕ → Targets} {i : ℕ} (h : i < k) : P i ⊆ group k P :=
  fun _ hp => mem_biUnion.mpr ⟨_,mem_range.mpr h,hp⟩

theorem prime_lists (R k : ℕ) (c : 0 < C) : ∃ P, Lists R k C P := by
  induction k with
  | zero =>
    exact ⟨fun _ => ∅,fun _ h => (Nat.not_lt_zero _ h).elim,
      fun _ _ _ h => (Nat.not_lt_zero _ h).elim,fun _ _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    obtain ⟨P,g⟩ := ih
    let A := group k P
    let Z := max R (A.sup id)
    obtain ⟨S,h,a⟩ := small_fee Z (div_pos (fee_pos g.all) c)
    let Q := fun i : ℕ => if i = k then S else P i
    have m (i) (hi : i < k) : Q i = P i := by simp [Q,hi.ne]
    have t : Q k = S := by simp [Q]
    refine ⟨Q,?_,?_,?_⟩
    · intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with l|rfl
      · rw [m i l]
        exact g.prime i l
      rw [t]
      exact fun p hp => ⟨(le_max_left _ _).trans_lt (h p hp).1,(h p hp).2⟩
    · intro i j u v
      have l : i < k := by omega
      rw [m i l]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ v) with r|rfl
      · rw [m j r]
        exact g.apart i j u r
      rw [t]
      apply disjoint_left.mpr
      intro p hp hs
      have d : p ≤ A.sup id := le_sup (f:=id) (group_mem l hp)
      exact (h p hs).1.not_ge (d.trans (le_max_right _ _))
    intro i j u v
    have l : i < k := by omega
    rw [m i l]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ v) with r|rfl
    · rw [m j r]
      exact g.ratio i j u r
    rw [t,mul_comm]
    exact ((lt_div_iff₀ c).mp a).trans_le (fee_antitone g.all (group_mem l))

theorem solve_digit {p a : ℕ} (hp : p.Prime) (pa : 0 < a) (l : a < p) (b : ℕ) :
    ∃ t, p ∣ a*t+b := by
  have cp := (hp.coprime_iff_not_dvd.mpr fun d => l.not_ge (Nat.le_of_dvd pa d)).symm
  obtain ⟨j,h⟩ := choose_digit pa hp.pos cp (p-b%p)
  have h' : a*j 1 ≡ p-b%p [MOD p] := by simpa [mul_comm] using (h 1).2
  refine ⟨j 1,Nat.modEq_zero_iff_dvd.mp (show a*j 1 + b ≡ 0 [MOD p] from ?_)⟩
  refine (h'.add (Nat.mod_modEq b p).symm).trans ?_
  rw [Nat.sub_add_cancel (Nat.mod_lt b hp.pos).le]
  exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)

end
end First.Ordering
