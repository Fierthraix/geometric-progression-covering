import Ledger
namespace First.Tiles
open Finset First.Compact
noncomputable section
open scoped Classical

def mark (Y m : ℕ) :=
  if h : ∃ r ∈ Pairs.band Y, r ∣ m then Classical.choose h else 1

def marked (S : Targets) (Y : ℕ) := (atoms S).image (mark Y)
def pairs (p q : ℕ) : Targets := {p^2,p*q,q^2}

theorem mark_count (S : Targets) (Y : ℕ) : (marked S Y).card ≤ (atoms S).card := card_image_le

theorem mark_ok {Y m : ℕ} (h : ∃ r ∈ Pairs.band Y, r ∣ m) :
    mark Y m ∈ Pairs.band Y ∧ mark Y m ∣ m := by
  unfold mark
  rw [dite_eq_left h]
  exact Classical.choose_spec h

variable {S : Targets} {Y Z p q n r : ℕ}

theorem base_pos (S : Targets) (Y Z : ℕ) : Pos (baseSet S Y Z) :=
  fun _ h => Nat.pos_of_mem_divisors (mem_filter.mp (mem_filter.mp h).1).1

theorem base_free (S : Targets) (Z : ℕ) (hp : p ∈ Pairs.band Y) :
    unused (baseSet S Y Z) p := fun _ h => (mem_filter.mp h).2 p hp

theorem pair_pos (hp : p.Prime) (hq : q.Prime) : Pos (pairs p q) := by
  intro x hx
  have a := hp.pos
  have b := hq.pos
  simp only [pairs,mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl <;> positivity

theorem pair_primes (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (m : n ∈ pairs p q) (d : r ∣ n) : r = p ∨ r = q := by
  rw [← Nat.prime_dvd_prime_iff_eq hr hp,← Nat.prime_dvd_prime_iff_eq hr hq]
  simp only [pairs,mem_insert,mem_singleton] at m
  rcases m with rfl|rfl|rfl
  · exact Or.inl (hr.dvd_of_dvd_pow d)
  · exact hr.dvd_mul.mp d
  · exact Or.inr (hr.dvd_of_dvd_pow d)

theorem pair_co {x : ℕ} (m : n ∈ pairs p q) (c : p.Coprime x) (d : q.Coprime x) :
    n.Coprime x := by
  simp only [pairs,mem_insert,mem_singleton] at m
  rcases m with rfl|rfl|rfl
  · exact c.pow_left _
  · exact c.mul_left d
  · exact d.pow_left _

theorem pair_mod (hz : 4*Y ≤ Z) (hp : p ∈ Pairs.band Y) (hq : q ∈ Pairs.band Y)
    (m : n ∈ pairs p q) : n ∣ modulus Z 1 := by
  have u := (Pairs.data hp).2.2.1
  have v := (Pairs.data hq).2.2.1
  have e := prime_base u ((Pairs.data hp).2.1.trans hz) (Nat.coprime_one_right _)
  have f := prime_base v ((Pairs.data hq).2.1.trans hz) (Nat.coprime_one_right _)
  have g := u.pos.trans_le ((Pairs.data hp).2.1.trans hz)
  refine dvd_trans (b:=base Z 1 ^ 2) ?_ (pow_dvd_pow _ (by omega : 2 ≤ 2*Z))
  simp only [pairs,mem_insert,mem_singleton] at m
  rcases m with rfl|rfl|rfl
  · exact pow_dvd_pow_of_dvd e _
  · rw [sq]; exact Nat.mul_dvd_mul e f
  · exact pow_dvd_pow_of_dvd f _

theorem pair_only (hp : p ∈ Pairs.band Y) (hq : q ∈ Pairs.band Y) (hr : r ∈ Pairs.band Y)
    (m : n ∈ blocks (pairs p q) (baseSet S Y Z)) (d : r ∣ n) : r = p ∨ r = q := by
  obtain ⟨b,hb,x,hx,rfl⟩ := blocks_mem.mp m
  have pr := (Pairs.data hr).2.2.1
  exact pair_primes (Pairs.data hp).2.2.1 (Pairs.data hq).2.2.1 pr hb
    ((pr.dvd_mul.mp d).resolve_right (base_free S Z hr _ hx))

theorem pair_cover {R : Set ℕ} (t : Tile S) (c : Complement S R) (hz : 4*Y ≤ Z)
    (hp : p ∈ Pairs.band Y) (hq : q ∈ Pairs.band Y) (a : p ∉ marked S Y) (b : q ∉ marked S Y) :
    blocks (pairs p q) (baseSet S Y Z) ⊆ labels Z R := by
  intro n m
  have h := m
  obtain ⟨d,hd,x,hx,rfl⟩ := blocks_mem.mp m
  have u := (Pairs.data hp).2.2.1
  have v := (Pairs.data hq).2.2.1
  have co := pair_co hd (u.coprime_iff_not_dvd.mpr (base_free S Z hp _ hx))
    (v.coprime_iff_not_dvd.mpr (base_free S Z hq _ hx))
  have dx := (Nat.mem_divisors.mp (mem_filter.mp (mem_filter.mp hx).1).1).1
  have dv := co.mul_dvd_of_dvd_of_dvd (pair_mod hz hp hq hd) dx
  refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dv,(modpos Z 1).ne'⟩,
    clear_mem t c (Nat.pos_of_dvd_of_pos dv (modpos Z 1)) ?_⟩
  intro i hi di
  by_cases w : ∃ r ∈ Pairs.band Y, r ∣ i
  · obtain ⟨j,k⟩ := mark_ok w
    have r : mark Y i ∈ marked S Y := mem_image_of_mem _ hi
    rcases pair_only hp hq j h (k.trans di) with eq|eq
    · exact a (eq ▸ r)
    · exact b (eq ▸ r)
  have z := pair_co hd (u.coprime_iff_not_dvd.mpr (fun g => w ⟨p,hp,g⟩))
    (v.coprime_iff_not_dvd.mpr (fun g => w ⟨q,hq,g⟩))
  exact (mem_filter.mp (mem_filter.mp hx).1).2 i hi (z.symm.dvd_of_dvd_mul_left di)

end
end First.Tiles
