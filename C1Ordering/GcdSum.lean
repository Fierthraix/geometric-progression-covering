import Overlap
namespace First.Spectrum
open Finset
noncomputable section

variable {b L x y d c : ℕ}

theorem split_divisor (hy : y ∈ selected b L) (dd : d ∣ quad b y) (e : d.gcd y = c) :
    c ∣ y ∧ d/c ∣ y+b ∧ c.Coprime (d/c) ∧ c*(d/c) = d := by
  subst c
  have py : 0 < y := by have := chosen hy; omega
  have pg := Nat.gcd_pos_of_pos_right d py
  have dc := Nat.gcd_dvd_left d y
  have dy := Nat.gcd_dvd_right d y
  have r : d/d.gcd y ∣ y/d.gcd y*(y+b) := by
    apply (Nat.mul_dvd_mul_iff_left pg).mp
    rw [Nat.mul_div_cancel' dc,← mul_assoc,Nat.mul_div_cancel' dy]
    exact dd
  have v := (Nat.coprime_div_gcd_div_gcd pg).dvd_of_dvd_mul_left r
  have u : y.Coprime (y+b) := Nat.coprime_self_add_right.mpr (chosen hy).2.2
  exact ⟨dy,v,(u.of_dvd_left dy).of_dvd_right v,Nat.mul_div_cancel' dc⟩

def key (b x y : ℕ) := (common b x y, (common b x y).gcd y)

theorem key_class {z : ℕ} (hy : y ∈ selected b L) (hz : z ∈ selected b L)
    (ey : key b x y = (d,c)) (ez : key b x z = (d,c)) : y ≡ z [MOD d] := by
  have f (t) (ht : t ∈ selected b L) (e : key b x t = (d,c)) :
      c ∣ t ∧ d/c ∣ t+b ∧ c.Coprime (d/c) ∧ c*(d/c) = d := by
    simp only [key,Prod.mk.injEq] at e
    exact split_divisor ht (e.1 ▸ (show common b x t ∣ quad b t from Nat.gcd_dvd_right _ _))
      (by rw [← e.1]; exact e.2)
  obtain ⟨u,v,h,r⟩ := f y hy ey
  obtain ⟨l,m,_⟩ := f z hz ez
  rw [← r,Nat.modEq_and_modEq_iff_modEq_mul h |>.symm]
  exact ⟨(Nat.modEq_zero_iff_dvd.mpr u).trans (Nat.modEq_zero_iff_dvd.mpr l).symm,
    Nat.ModEq.add_right_cancel (Nat.ModEq.refl b)
      ((Nat.modEq_zero_iff_dvd.mpr v).trans (Nat.modEq_zero_iff_dvd.mpr m).symm)⟩

def others (b L x : ℕ) := (selected b L).erase x

theorem key_bound (b L x d c : ℕ) :
    ((others b L x).filter fun y => key b x y = (d,c)).card ≤ 2*b/d + 1 := by
  suffices ((others b L x).filter fun y => key b x y = (d,c)).card ≤
      (range (2*b/d+1)).card by simpa using this
  refine card_le_card_of_injOn (fun y => y/d) ?_ ?_
  · intro y hy
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (chosen (mem_of_mem_erase (mem_filter.mp hy).1)).2.1.le))
  intro y hy z hz e
  have m : y%d = z%d := key_class (mem_of_mem_erase (mem_filter.mp hy).1)
    (mem_of_mem_erase (mem_filter.mp hz).1) (mem_filter.mp hy).2 (mem_filter.mp hz).2
  change y/d = z/d at e
  exact (Nat.mod_add_div y d).symm.trans (by rw [m,e,Nat.mod_add_div])

theorem key_sum (s : Scale b L) (hx : x ∈ selected b L) (d c : ℕ) :
    (∑ y ∈ others b L x with key b x y = (d,c), common b x y) * L^4 ≤ 3*b^2 := by
  let T := (others b L x).filter fun y => key b x y = (d,c)
  change (∑ y ∈ T, common b x y)*_ ≤ _
  by_cases u : T.Nonempty
  · obtain ⟨y,hy⟩ := u
    have e (z) (hz : z ∈ T) : common b x z = d := congrArg Prod.fst (mem_filter.mp hz).2
    obtain ⟨ne,m⟩ := mem_erase.mp (mem_filter.mp hy).1
    have k := overlap_small s hx m ne.symm
    rw [e y hy] at k
    have w : T.card*d ≤ 2*b+d :=
      (Nat.mul_le_mul_right _ (key_bound b L x d c)).trans (by
        rw [Nat.add_mul,one_mul]; exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _)
    rw [sum_congr rfl e,sum_const,smul_eq_mul]
    refine (Nat.mul_le_mul_right _ w).trans ?_
    rw [Nat.add_mul]
    nlinarith [Nat.mul_le_mul_left b (s.pow (by decide : 4 ≤ 48))]
  rw [not_nonempty_iff_eq_empty.mp u,sum_empty,zero_mul]
  exact Nat.zero_le _

theorem gcd_sum (s : Scale b L) (hx : x ∈ selected b L) :
    64*(∑ y ∈ others b L x, common b x y) ≤ b^2 := by
  let D := (quad b x).divisors
  have a : ∀ y ∈ others b L x, key b x y ∈ D ×ˢ D := by
    intro y _
    have g : common b x y ∣ quad b x := Nat.gcd_dvd_left _ _
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨g,(qpos s hx).ne'⟩,
      Nat.mem_divisors.mpr ⟨(Nat.gcd_dvd_left _ y).trans g,(qpos s hx).ne'⟩⟩
  have c : D.card ≤ L := s.tau _ (quad_range hx).2
  have t : (D ×ˢ D).card * 192 ≤ L^4 := by
    rw [card_product]
    exact (Nat.mul_le_mul (Nat.mul_le_mul c c)
      ((by decide : 192 ≤ 100^2).trans (Nat.pow_le_pow_left s.large _))).trans_eq (by ring)
  apply Nat.le_of_mul_le_mul_right _ (pow_pos s.pos 4)
  rw [← sum_fiberwise_of_maps_to a, mul_assoc,Finset.sum_mul]
  calc
    _ ≤ 64*(∑ _ ∈ D ×ˢ D, 3*b^2) :=
      Nat.mul_le_mul_left _ (sum_le_sum fun i _ => key_sum s hx i.1 i.2)
    _ = b^2*((D ×ˢ D).card*192) := by rw [sum_const,smul_eq_mul]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ t

end
end First.Spectrum
