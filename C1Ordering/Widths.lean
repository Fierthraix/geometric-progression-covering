import Grid
namespace First.Grid
open Finset

def width (p q A T j : ℕ) :=
  ((range (A+1)).filter fun i => p^i*q^j ≤ T).card

theorem mem_width {p : ℕ} (hp : 0 < p) (q A T j i : ℕ) :
    i < width p q A T j ↔ i ≤ A ∧ p^i*q^j ≤ T := by
  let S := (range (A+1)).filter fun k => p^k*q^j ≤ T
  constructor
  · intro h
    change i < S.card at h
    by_contra e
    have s : S ⊆ range i := by
      intro k hk
      obtain ⟨u,v⟩ := mem_filter.mp hk
      have := mem_range.mp u
      apply mem_range.mpr
      by_contra! l
      exact e ⟨by omega,(Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp l)).trans v⟩
    exact h.not_ge ((card_le_card s).trans_eq (card_range _))
  · rintro ⟨hi,h⟩
    have s : range (i+1) ⊆ S := by
      intro k hk
      have u := mem_range.mp hk
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp (by omega : k ≤ i))).trans h⟩
    have := card_le_card s
    rw [card_range] at this
    exact this

theorem grid_divisors {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (A B T : ℕ) :
    localSet (p^A*q^B) T = grid p q (range (B+1)) (width p q A T) := by
  ext x
  constructor
  · intro hx
    obtain ⟨h,d⟩ := mem_filter.mp hx
    obtain ⟨a,b,da,db,rfl⟩ := Nat.dvd_mul.mp d
    obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow hp).mp da
    obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow hq).mp db
    exact mem_biUnion.mpr ⟨j,mem_range.mpr (by omega),mem_image.mpr ⟨i,
      mem_range.mpr ((mem_width hp.pos _ _ _ _ _).mpr ⟨hi,(mem_Icc.mp h).2⟩),rfl⟩⟩
  · intro hx
    obtain ⟨j,hj,s⟩ := mem_biUnion.mp hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp s
    obtain ⟨a,b⟩ := (mem_width hp.pos _ _ _ _ _).mp (mem_range.mp hi)
    have := mem_range.mp hj
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _),b⟩,
      mul_dvd_mul (Nat.pow_dvd_pow _ a) (Nat.pow_dvd_pow _ (by omega : j ≤ B))⟩

def prefixCost (p q A B T : ℕ) := cost (range (B+1)) (width p q A T)

theorem prefix_correct {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (A B T : ℕ) : localBill (p^A*q^B) T = prefixCost p q A B T := by
  rw [localBill,grid_divisors hp hq]
  exact exact_cost hp.one_lt hq (hq.coprime_iff_not_dvd.mp
    ((Nat.coprime_primes hq hp).mpr ne.symm)) _ _

end First.Grid

