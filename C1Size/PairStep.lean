import PairCost
namespace First.Tiles
open Finset First.Compact

theorem step {S : Targets} {p q : ℕ} (t : Tile S)
    (hp : p.Prime) (hq : q.Prime) (l : p < q) (a : unused S p) (b : unused S q) :
    wt q / 450 ≤ price S - price (blocks (pool p q) S) + (wt p - wt q) := by
  let D := pool p q
  let A : Targets := {p^2,p*q,q^2}
  have i : p^2 < p*q := by rw [sq]; exact Nat.mul_lt_mul_of_pos_left l hp.pos
  have j : p*q < q^2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_right l hq.pos
  have k : p^2 < q^2 := i.trans j
  have d : A ⊆ D := by
    intro x hx
    have h : 0 < p^2*q^2 := Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)
    refine Nat.mem_divisors.mpr ⟨?_,h.ne'⟩
    simp only [A,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact dvd_mul_right _ _
    · exact ⟨p*q,by ring⟩
    · exact dvd_mul_left _ _
  have m : ∀ x ∈ A, p^2 ≤ x := by
    intro x hx
    simp only [A,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact le_rfl
    · exact i.le
    · exact k.le
  have plan : ∀ x ∈ S, F (A.image (·*x)) ≤ 2 := by
    intro x hx
    have e : A.image (·*x) = OddCover.packet (p^2) (p*q) (q^2) x := by
      simp only [A,OddCover.packet,image_insert,image_singleton]
    rw [e]
    exact OddCover.packet_line (pow_pos hp.pos 2) i (by ring) x (t.1 x hx)
  have g := price_discount t (pool_tile hp hq) (pool_away hp hq a b) d
    (d (show p^2 ∈ A by simp [A])) m plan
  rw [Nat.cast_pow] at g
  have w : 3 * wt q ≤ recip A := by
    have e : (A.card:ℚ) = 3 := by simp [A,i.ne,j.ne,k.ne]
    have z : (∑ _x ∈ A, wt q) = 3 * wt q := by rw [sum_const,nsmul_eq_mul,e]
    rw [← z]
    apply sum_le_sum
    intro x hx
    have u : x ≤ q^2 := by
      simp only [A,mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl|rfl
      · exact k.le
      · exact j.le
      · exact le_rfl
    have v : 0 < x := (pool_tile hp hq).1 x (d hx)
    apply one_div_le_one_div_of_le (by exact_mod_cast v)
    exact_mod_cast u
  have z : 0 ≤ wt q := by unfold wt; positivity
  have lo := price_lower t
  have v : 102/100 * wt q ≤ recip A * price S := by
    have r : 0 ≤ price S := by linarith
    linarith [mul_le_mul_of_nonneg_right w r,mul_le_mul_of_nonneg_left lo z]
  have w1 : 1 ≤ recip D := (pool_size hp hq l).1
  have w9 : recip D ≤ 9 := (pool_size hp hq l).2
  have u := mul_le_mul_of_nonneg_right w1 (sub_nonneg.mpr (wt_mono hp.pos l.le))
  let f := price S - price (blocks D S) + (wt p - wt q)
  change recip A * price S - wt p ≤ recip D * (price S - price (blocks D S)) at g
  have r : wt q / 50 ≤ recip D * f := by
    unfold f
    linarith
  have h : 0 ≤ f := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ recip D*f) (by linarith)
  change wt q / 450 ≤ f
  linarith [mul_le_mul_of_nonneg_right w9 h]

end First.Tiles

