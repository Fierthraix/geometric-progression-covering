import Curve
namespace First.Spectrum
open Finset
noncomputable section
open scoped Classical

variable {b L x y : ℕ}

theorem Scale.pos (s : Scale b L) : 0 < L := by have := s.large; omega
theorem Scale.pb (s : Scale b L) : 0 < b :=
  lt_of_lt_of_le (pow_pos s.pos _) s.fits
theorem Scale.pow (s : Scale b L) {k : ℕ} (h : k ≤ 48) : L^k ≤ b :=
  (Nat.pow_le_pow_right s.pos h).trans s.fits

def units (b : ℕ) : Targets := (Ico b (2*b)).filter fun x => x.Coprime b

theorem units_card (b : ℕ) : (units b).card = b.totient := by
  rw [Nat.totient_eq_card_coprime]
  symm
  apply card_bij (fun x _ => x+b)
  · intro x hx
    obtain ⟨g,c⟩ := mem_filter.mp hx
    have := mem_range.mp g
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,by simpa using c.symm⟩
  · intro a _ c _ e
    exact Nat.add_right_cancel e
  intro x hx
  obtain ⟨m,c⟩ := mem_filter.mp hx
  obtain ⟨l,h⟩ := mem_Ico.mp m
  have e : x-b+b = x := by omega
  refine ⟨x-b,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,e⟩
  have g : (x-b+b).Coprime b := by rwa [e]
  exact (show (x-b).Coprime b by simpa using g).symm

def shortRatios (L : ℕ) := ((Icc 1 (6*L^4)) ×ˢ (Icc 1 (6*L^4))).filter
    (fun t => t.1 ≠ t.2)
def crowded (b L : ℕ) := (shortRatios L).biUnion (fun t => arc b t.1 t.2)
def selected (b L : ℕ) := units b \ crowded b L

theorem crowded_count (s : Scale b L) :
    (crowded b L).card ≤ (6*L^4)^2 * (L^12*L^12 + (4*b/L^12+1)) := by
  have a : (shortRatios L).card ≤ (6*L^4)^2 :=
    (card_filter_le _ _).trans (by simp [Nat.card_Icc,sq])
  refine card_biUnion_le.trans ?_
  refine (sum_le_sum (fun t ht => arc_card s.pb
    (mem_Icc.mp (mem_product.mp (mem_filter.mp ht).1).1).1
    (mem_Icc.mp (mem_product.mp (mem_filter.mp ht).1).2).1
    (mem_filter.mp ht).2 (pow_pos s.pos 12))).trans ?_
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ a

theorem crowded_small (s : Scale b L) :
    2*L*(crowded b L).card ≤ b := by
  have t : (L^12*L^12+(4*b/L^12+1))*L^12 ≤ 6*b := by
    have a : L^12*L^12*L^12 ≤ b := by rw [← pow_add,← pow_add]; exact s.pow (by decide)
    have c := s.pow (by decide : 12 ≤ 48)
    rw [Nat.add_mul,Nat.add_mul,one_mul]
    have := Nat.div_mul_le_self (4*b) (L^12)
    omega
  have c : 432 ≤ L^3 := (by norm_num : 432 ≤ 100^3).trans (Nat.pow_le_pow_left s.large _)
  have a : 2*L*(6*L^4)^2*6 ≤ L^12 :=
    calc
      _ = L^9*432 := by ring
      _ ≤ L^9*L^3 := Nat.mul_le_mul_left _ c
      _ = _ := by ring
  apply Nat.le_of_mul_le_mul_right _ (pow_pos s.pos 12)
  calc
    _ ≤ 2*L*((6*L^4)^2*(L^12*L^12+(4*b/L^12+1)))*L^12 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (crowded_count s))
    _ = (2*L*(6*L^4)^2)*((L^12*L^12+(4*b/L^12+1))*L^12) := by ring
    _ ≤ (2*L*(6*L^4)^2)*(6*b) := Nat.mul_le_mul_left _ t
    _ ≤ b*L^12 := by rw [← mul_assoc,mul_comm b]; exact Nat.mul_le_mul_right _ a

theorem many_selected (s : Scale b L) : b.totient ≤ 2*(selected b L).card := by
  have u := (divisor_totient s.pb).trans (Nat.mul_le_mul_right _
    (s.tau b (by nlinarith [s.pb])))
  have g : 2*(crowded b L).card ≤ b.totient := by
    apply Nat.le_of_mul_le_mul_left _ s.pos
    rw [← mul_assoc,mul_comm L]
    exact (crowded_small s).trans u
  have w := le_card_sdiff (crowded b L) (units b)
  rw [units_card] at w
  unfold selected
  omega

end
end First.Spectrum
