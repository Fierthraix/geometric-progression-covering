import Mark
namespace First.Tiles
open Finset First.Compact

theorem pair_benefit {S : Targets} {p q Y Z : ℕ} (t : Tile S)
    (h1 : p ∈ Pairs.band Y) (h2 : q ∈ Pairs.band Y) (l : p < q) :
    recip (baseSet S Y Z) * (102/100*wt q - wt p) ≤
      benefit S (blocks (pairs p q) (baseSet S Y Z)) := by
  have hp := (Pairs.data h1).2.2.1
  have hq := (Pairs.data h2).2.2.1
  let U := baseSet S Y Z
  let A := pairs p q
  have pa : Pos A := pair_pos hp hq
  have pu : Pos U := base_pos _ _ _
  have i : p^2 < p*q := by rw [sq]; exact Nat.mul_lt_mul_of_pos_left l hp.pos
  have j : p*q < q^2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_right l hq.pos
  have k : p^2 < q^2 := i.trans j

  have m : ∀ x ∈ A, p^2 ≤ x := by
    intro x hx
    simp only [A,pairs,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact le_rfl
    · exact i.le
    · exact k.le
  have plan : ∀ x ∈ S, F (A.image (·*x)) ≤ 2 := by
    intro x hx
    have e : A.image (·*x) = OddCover.packet (p^2) (p*q) (q^2) x := by
      simp only [A,pairs,OddCover.packet,image_insert,image_singleton]
    rw [e]
    exact OddCover.packet_line (pow_pos hp.pos 2) i (by ring) x (t.1 x hx)

  have w : 3 * wt q ≤ recip A := by
    have e : (A.card:ℚ) = 3 := by simp [A,pairs,i.ne,j.ne,k.ne]
    have z : (∑ _x ∈ A, wt q) = 3 * wt q := by rw [sum_const,nsmul_eq_mul,e]
    rw [← z]
    apply sum_le_sum
    intro x hx
    have u : x ≤ q^2 := by
      simp only [A,pairs,mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl|rfl
      · exact k.le
      · exact j.le
      · exact le_rfl
    have v : 0 < x := pa _ hx
    apply one_div_le_one_div_of_le (by exact_mod_cast v)
    exact_mod_cast u
  have z : 0 ≤ wt q := by unfold wt; positivity
  have lo := price_lower t
  have v : 102/100 * wt q ≤ recip A * price S := by
    have r : 0 ≤ price S := by linarith
    linarith [mul_le_mul_of_nonneg_right w r,mul_le_mul_of_nonneg_left lo z]

  have co : ∀ d ∈ A, ∀ x ∈ U, d.Coprime x := fun _ hd x hx =>
    pair_co hd (hp.coprime_iff_not_dvd.mpr (base_free S Z h1 x hx))
      (hq.coprime_iff_not_dvd.mpr (base_free S Z h2 x hx))
  have e := mass_packets t.1 pa (show p^2 ∈ A by simp [A,pairs]) m plan
  rw [sdiff_self,show recip ⊥ = 0 by simp [recip],zero_mul,zero_add,Nat.cast_pow] at e
  have g := mass_upper pu (blocks_pos pa t.1)
  have h : mass (blocks U (blocks A S)) / (2*recip S) ≤ recip U * wt p := by
    have r := g.trans (mul_le_mul_of_nonneg_left e (rec_nonneg _))
    rw [div_le_iff₀ (mul_pos (by norm_num : (0:ℚ)<2) (recip_pos t))]
    exact r.trans_eq (by unfold wt; ring)
  change recip U * (102/100*wt q - wt p) ≤ benefit S (blocks A U)
  rw [benefit,blocks_recip pa co,blocks_exchange]
  linarith [mul_le_mul_of_nonneg_left v (rec_nonneg U)]

end First.Tiles
