import Interval
namespace First
open Finset
noncomputable section

variable {Y a b M x y : ℕ}

/-- Pick a small correction so that (j*M)*s lies in class a mod b. -/
theorem choose_digit (hm : 0 < M) (hb : 0 < b) (c : M.Coprime b) (a : ℕ) :
    ∃ j : ℕ → ℕ, ∀ x : ℕ, j x < b ∧ j x*M*x.gcd M ≡ a [MOD b] := by
  have ex (x : ℕ) : ∃ i, i < b ∧ i*M*x.gcd M ≡ a [MOD b] := by
    let s := x.gcd M
    have ps : 0 < s := Nat.gcd_pos_of_pos_right _ hm
    have co : (M*s).Coprime b := c.mul_left (c.of_dvd_left (Nat.gcd_dvd_right x M))
    let v := Nat.chineseRemainder co 0 a
    have h : M*s ∣ v.val := Nat.modEq_zero_iff_dvd.mp v.property.1
    have l : v.val < M*s*b := Nat.chineseRemainder_lt_mul co 0 a (mul_pos hm ps).ne' hb.ne'
    obtain ⟨i,e⟩ := h
    refine ⟨i,(Nat.mul_lt_mul_left (mul_pos hm ps)).mp (e ▸ l),?_⟩
    have z := v.property.2
    rw [e] at z
    change i*M*s ≡ a [MOD b]
    rw [mul_assoc,mul_comm i]
    exact z
  choose j t using ex
  exact ⟨j,t⟩

structure Code (M a b : ℕ) where
  j : ℕ → ℕ
  spec : ∀ x : ℕ, j x < b ∧ j x*M*x.gcd M ≡ a [MOD b]

namespace Code
variable (c : Code M a b)
def next (x : ℕ) := b * part M x + (c.j x + b*a)*M
def lift (x : ℕ) := c.next x * x.gcd M

theorem next_pos (hb : 0 < b) (hx : 0 < x) : 0 < c.next x :=
  lt_of_lt_of_le (Nat.mul_pos hb (partpos M hx)) (Nat.le_add_right _ _)

theorem next_cop (cm : M.Coprime b) (r : regular M x) : (c.next x).Coprime M :=
  (Nat.coprime_add_mul_right_left _ _ _).mpr (cm.symm.mul_left r)

theorem read (hm : 0 < M) (cm : M.Coprime b) (r : regular M x) :
    part M (c.lift x) = c.next x := part_eq hm (c.next_cop cm r) (Nat.gcd_dvd_right x M)

theorem read_inj (hb : 0 < b) (cm : M.Coprime b) (h : c.next x = c.next y) :
    part M x = part M y := by
  have e (z : ℕ) : c.next z ≡ c.j z*M [MOD b] := by
    unfold next
    rw [show b * part M z + (c.j z + b*a)*M = b*(part M z+a*M)+c.j z*M by ring]
    simp
  have eq : c.j x*M ≡ c.j y*M [MOD b] := (e x).symm.trans (h.symm ▸ e y)
  have w := (Nat.ModEq.cancel_right_of_coprime cm.symm.gcd_eq_one eq).eq_of_lt_of_lt
    (c.spec x).1 (c.spec y).1
  unfold next at h
  rw [w] at h
  exact Nat.eq_of_mul_eq_mul_left hb (Nat.add_right_cancel h)

theorem inject (hm : 0 < M) (hb : 0 < b) (cm : M.Coprime b)
    (rx : regular M x) (ry : regular M y) (e : c.lift x = c.lift y) : x = y := by
  have g : c.next x = c.next y := by rw [← c.read hm cm rx,← c.read hm cm ry,e]
  have d : x.gcd M = y.gcd M := by
    have u := identify (c.next_cop cm rx) (Nat.gcd_dvd_right x M)
    have v := identify (c.next_cop cm ry) (Nat.gcd_dvd_right y M)
    exact u.symm.trans ((congrArg (fun z => Nat.gcd z M) e).trans v)
  calc
    x = part M x * x.gcd M := (decomp M x).symm
    _ = part M y * y.gcd M := by rw [c.read_inj hb cm g,d]
    _ = y := decomp M y

theorem residue (x : ℕ) : c.lift x ≡ a [MOD b] := by
  have u : b*(x+a*M*x.gcd M) ≡ 0 [MOD b] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  have v := u.add (c.spec x).2
  have e : c.lift x = b*(x+a*M*x.gcd M)+c.j x*M*x.gcd M := by
    unfold lift next
    linear_combination b*(decomp M x)
  rw [e]
  simpa using v

theorem cop (co : a.Coprime b) (x : ℕ) : (c.lift x).Coprime b :=
  (c.residue x).gcd_eq.trans co.gcd_eq_one

theorem low (hm : 0 < M) (hb : 0 < b) (x : ℕ) : a ≤ c.lift x := by
  have v := Nat.gcd_pos_of_pos_right x hm
  calc
    a ≤ b*a := Nat.le_mul_of_pos_left _ hb
    _ ≤ c.j x+b*a := Nat.le_add_left _ _
    _ ≤ (c.j x+b*a)*M := Nat.le_mul_of_pos_right _ hm
    _ ≤ c.next x := Nat.le_add_left _ _
    _ ≤ c.lift x := Nat.le_mul_of_pos_right _ v

theorem high (hm : 0 < M) (x : ℕ) : c.lift x ≤ b*(x+(a+1)*M*M) := by
  have j : c.j x+b*a ≤ b*(a+1) := by rw [mul_add,mul_one,add_comm]; exact Nat.add_le_add_left (c.spec x).1.le _
  have g : x.gcd M ≤ M := Nat.le_of_dvd hm (Nat.gcd_dvd_right x M)
  calc
    c.lift x = b*x+(c.j x+b*a)*M*x.gcd M := by
      unfold lift next
      rw [add_mul (b*part M x),mul_assoc b, decomp]
    _ ≤ b*x+b*(a+1)*M*M := by gcongr
    _ = _ := by ring

end Code
end
end First
