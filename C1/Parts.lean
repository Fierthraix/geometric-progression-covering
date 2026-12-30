import Transport
namespace First
open Finset ReverseCover
noncomputable section

def base (Y b : ℕ) := ∏ i ∈ (Icc 1 Y).filter (fun i => i.Coprime b), i
def modulus (Y b : ℕ) := (base Y b)^(2*Y)

def part (M x : ℕ) := x / x.gcd M
def regular (M x : ℕ) := (part M x).Coprime M
instance (M x : ℕ) : Decidable (regular M x) := inferInstanceAs (Decidable (Nat.Coprime _ _))

variable {Y b x y M p : ℕ}

theorem modpos (Y b : ℕ) : 0 < modulus Y b := by
  exact pow_pos (prod_pos fun _ hi => (mem_Icc.mp (mem_filter.mp hi).1).1) _

theorem modcop (Y b : ℕ) : (modulus Y b).Coprime b :=
  (Nat.coprime_prod_left_iff.mpr (fun _ hi => (mem_filter.mp hi).2)).pow_left _

theorem prime_base (hp : p.Prime) (py : p ≤ Y) (cp : p.Coprime b) : p ∣ base Y b :=
  dvd_prod_of_mem (fun i => i) (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,py⟩,cp⟩)

theorem prime_mod (hY : 0 < Y) (hp : p.Prime) (py : p ≤ Y) (cp : p.Coprime b) :
    p ∣ modulus Y b :=
  dvd_pow (prime_base hp py cp) (by omega)

theorem prime_small (hp : p.Prime) (h : p ∣ modulus Y b) : p ≤ Y := by
  have hh : p ∣ base Y b := hp.dvd_of_dvd_pow h
  obtain ⟨i,hi,d⟩ := ((Nat.prime_iff.mp hp).dvd_finsetProd_iff (fun j => j)).mp hh
  obtain ⟨i1,i2⟩ := mem_Icc.mp (mem_filter.mp hi).1
  exact (Nat.le_of_dvd i1 d).trans i2

theorem decomp (M x : ℕ) : part M x * x.gcd M = x := Nat.div_mul_cancel (Nat.gcd_dvd_left x M)
theorem partpos (M : ℕ) (hx : 0 < x) : 0 < part M x := by
  exact Nat.pos_of_mul_pos_right (show 0 < part M x * x.gcd M from (decomp M x).symm ▸ hx)

theorem part_le (M x : ℕ) : part M x ≤ x := Nat.div_le_self _ _

theorem identify {t s : ℕ} (ct : t.Coprime M) (ds : s ∣ M) :
    (t*s).gcd M = s := by
  obtain ⟨w,rfl⟩ := ds
  have u : t.Coprime w := ct.of_dvd_right (dvd_mul_left _ _)
  rw [mul_comm t,Nat.gcd_mul_left,u.gcd_eq_one,mul_one]

theorem part_eq {t s : ℕ} (hm : 0 < M) (ct : t.Coprime M) (ds : s ∣ M) :
    part M (t*s) = t := by
  rw [part,identify ct ds,Nat.mul_div_cancel _ (Nat.pos_of_dvd_of_pos ds hm)]

theorem omission (hx : 0 < x) (bad : ¬regular (modulus Y b) x) :
    ∃ p ∈ Icc 1 Y, 2 ≤ p ∧ p^(2*Y) ∣ x := by
  let m := modulus Y b
  obtain ⟨p,hp,pt,pm⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
  have py := prime_small hp pm
  have cop : p.Coprime b := (modcop Y b).of_dvd_left pm
  have big : p^(2*Y) ∣ m := pow_dvd_pow_of_dvd (prime_base hp py cop) _
  have g : (part m x).Coprime (m/x.gcd m) :=
    Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ hx)
  have dis : (p^(2*Y)).Coprime (m/x.gcd m) := (g.of_dvd_left pt).pow_left _
  refine ⟨p,mem_Icc.mpr ⟨hp.pos,py⟩,hp.two_le,?_⟩
  apply dvd_trans _ (Nat.gcd_dvd_left x m)
  exact dis.dvd_of_dvd_mul_right (by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right x m)]; exact big)

theorem rough_eq (hY : 0 < Y) (hx : 0 < x) (hy : 0 < y)
    (cx : x.Coprime b) (cy : y.Coprime b)
    (rx : regular (modulus Y b) x) (ry : regular (modulus Y b) y)
    (e : Same Y x y) : part (modulus Y b) x = part (modulus Y b) y := by
  let m := modulus Y b
  apply Nat.eq_of_factorization_eq (partpos m hx).ne' (partpos m hy).ne'
  intro p
  by_cases hp : p.Prime
  · rcases le_or_gt p Y with py|py
    · have small (z : ℕ) (cz : z.Coprime b) (rz : regular m z) : (part m z).factorization p = 0 := by
        apply Nat.factorization_eq_zero_of_not_dvd
        intro d
        have dz : p ∣ z := (dvd_mul_of_dvd_left d (z.gcd m)).trans (dvd_of_eq (decomp m z))
        have pm : p ∣ m := prime_mod hY hp py (cz.of_dvd_left dz)
        exact (hp.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left d rz)) pm
      exact (small x cx rx).trans (small y cy ry).symm
    · have large (z : ℕ) (hz : 0 < z) : (part m z).factorization p = z.factorization p := by
        have no : ¬ p ∣ z.gcd m := fun d =>
          py.not_ge (prime_small hp (d.trans (Nat.gcd_dvd_right z m)))
        have w := Nat.factorization_mul (partpos m hz).ne' (Nat.gcd_pos_of_pos_left m hz).ne'
        rw [decomp] at w
        rw [w,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd no,add_zero]
      exact (large x hx).trans ((e p py hp).trans (large y hy).symm)
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp,Nat.factorization_eq_zero_of_not_prime _ hp]

end
end First
