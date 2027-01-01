import SizeLower
namespace First.Tiles
open Finset First.Compact
noncomputable section

def height (Y p : ℕ) := if p^4 ≤ Y then 2*Y else 12
def cut (Y : ℕ) := ∏ p ∈ Y.primesLE, p^(height Y p)
def overflow (Y : ℕ) := Y.primesLE.image (fun p => p^(height Y p+1))

theorem cut_pos (Y : ℕ) : 0 < cut Y :=
  prod_pos (fun p hp => pow_pos (smallPr _ p hp).pos _)

theorem cut_dvd {Y : ℕ} (y : 6 ≤ Y) : cut Y ∣ modulus Y 1 := by
  apply (Nat.factorization_le_iff_dvd (cut_pos Y).ne' (modpos Y 1).ne').mp
  intro p
  rw [cut,primeprod (smallPr Y)]
  split
  · rename_i hp
    obtain ⟨h,g⟩ := Nat.mem_primesLE.mp hp
    have d := prime_base g h (Nat.coprime_one_right _)
    apply (g.pow_dvd_iff_le_factorization (modpos Y 1).ne').mp
    apply dvd_trans (pow_dvd_pow_of_dvd d _)
    exact pow_dvd_pow _ (by unfold height; split <;> omega)
  exact Nat.zero_le _

theorem overflow_big {Y x : ℕ} (y : 6 ≤ Y) (h : x ∈ overflow Y) : Y^3 ≤ x := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp h
  have q := (smallPr _ p hp).two_le
  rw [height]
  split
  · refine (cube_bound (by omega : 2 ≤ Y)).trans ?_
    have v := Nat.pow_le_pow_left (by nlinarith : 4 ≤ p^2) Y
    rw [← pow_mul] at v
    exact v.trans (Nat.pow_le_pow_right (by omega) (by omega))
  next h =>
    have v := Nat.pow_le_pow_left (by omega : Y ≤ p^4) 3
    rw [← pow_mul] at v
    exact v.trans (Nat.pow_le_pow_right (by omega) (by decide))

theorem includes (Y : ℕ) :
    clean (modulus Y 1).divisors (overflow Y) ⊆ (cut Y).divisors := by
  intro x hx
  obtain ⟨m,o⟩ := mem_filter.mp hx
  have p := Nat.pos_of_mem_divisors m
  refine Nat.mem_divisors.mpr ⟨(Nat.factorization_le_iff_dvd p.ne' (cut_pos Y).ne').mp ?_,
    (cut_pos Y).ne'⟩
  intro r
  rw [cut,primeprod (smallPr Y)]
  split
  next hr =>
    apply le_of_not_gt
    intro v
    exact o _ (mem_image_of_mem _ hr) (((smallPr Y r hr).pow_dvd_iff_le_factorization p.ne').mpr v)
  next hr =>
    have e : r ∉ x.factorization.support := by
      rw [Nat.support_factorization]
      intro a
      obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp a
      exact hr (Nat.mem_primesLE.mpr ⟨prime_small pr (dv.trans (Nat.mem_divisors.mp m).1),pr⟩)
    exact (Finsupp.notMem_support_iff.mp e).le

theorem rho_simple {B : Targets} (p : ∀ i ∈ B, 0 < i) {x : ℚ}
    (q : 0 ≤ x) (h : ∀ i ∈ B, 1/(i:ℚ) ≤ x) :
    1 - B.card*x ≤ rho B := by
  induction B using Finset.induction_on with
  | empty => simp [rho]
  | @insert i B n ih =>
    have pi := p i (mem_insert_self _ _)
    have g := h i (mem_insert_self _ _)
    have v := ih (fun j hj => p j (mem_insert_of_mem hj)) (fun j hj => h j (mem_insert_of_mem hj))
    rw [rho,prod_insert n,card_insert_of_notMem n,Nat.cast_add,Nat.cast_one]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left v (factor_nonneg pi))
    unfold factor
    linarith [mul_nonneg (by positivity : (0:ℚ) ≤ 1/(i:ℚ)) (by positivity : 0 ≤ B.card*x)]

theorem overflow_rho {Y : ℕ} (y : 6 ≤ Y) :
    1-1/(Y:ℚ)^2 ≤ rho (overflow Y) := by
  have z : 0 < Y := by omega
  have v : (overflow Y).card ≤ Y := by
    refine card_image_le.trans ?_
    have h : Y.primesLE ⊆ Icc 1 Y := by
      intro i hi
      obtain ⟨l,g⟩ := Nat.mem_primesLE.mp hi
      exact mem_Icc.mpr ⟨g.pos,l⟩
    exact (card_le_card h).trans (by simp [Nat.card_Icc])
  have r := rho_simple (B:=overflow Y) (fun i hi => (pow_pos z 3).trans_le (overflow_big y hi))
    (by positivity : (0:ℚ) ≤ 1/(Y:ℚ)^3)
    (fun i hi => one_div_le_one_div_of_le (by positivity) (by exact_mod_cast overflow_big y hi))
  refine le_trans ?_ r
  apply sub_le_sub le_rfl
  have e : (Y:ℚ)*(1/(Y:ℚ)^3) = 1/(Y:ℚ)^2 := by field_simp
  rw [← e]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast v) (by positivity)

end
end First.Tiles

