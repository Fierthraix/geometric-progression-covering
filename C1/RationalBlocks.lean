import Parametrize

namespace Padded
open Progress
noncomputable section

def Frac (q : ℝ) := ∃ a b : ℕ, 0 < b ∧ q*b = a

def RationalPair (p : ℝ × ℝ) := Frac p.1 ∧ Frac p.2

theorem one : Frac 1 := ⟨1,1,by decide,by simp⟩

theorem frac_pow {q : ℝ} (h : Frac q) (j : ℕ) : Frac (q^j) := by
  obtain ⟨a,b,hb,e⟩ := h
  exact ⟨a^j,b^j,pow_pos hb _,by rw [Nat.cast_pow,Nat.cast_pow,← mul_pow,e]⟩

theorem frac_div {q r : ℝ} (h : Frac (q*r)) (t : Frac r) (hr : 0 < r) : Frac q := by
  obtain ⟨a,b,hb,e⟩ := h
  obtain ⟨c,d,hd,g⟩ := t
  have pc : (0:ℝ) < c := by rw [← g]; positivity
  have p : 0 < c := by exact_mod_cast pc
  refine ⟨a*d,c*b,mul_pos p hb,?_⟩
  rw [Nat.cast_mul,Nat.cast_mul,← g,← e]
  ring

theorem period {q : ℝ} (hq : 1 < q) :
    ∃ r : ℝ, 1 < r ∧ Frac r ∧ ∀ j : ℕ, Frac (q^j) → ∃ i ≤ j, q^j = r^i := by
  classical
  by_cases h : ∃ m : ℕ, 0 < m ∧ Frac (q^m)
  · let t := Nat.find h
    obtain ⟨pt,f⟩ := Nat.find_spec h
    refine ⟨q^t,one_lt_pow₀ hq pt.ne',f,fun j g => ?_⟩
    have pos := zero_lt_one.trans hq
    have u : Frac (q^(j%t)*(q^t)^(j/t)) := by rw [← pow_mul,← pow_add,Nat.mod_add_div]; exact g
    have w : Frac (q^(j%t)) := frac_div u (frac_pow f _) (by positivity)
    have z : j%t = 0 := by
      by_contra! ne
      exact Nat.find_min h (Nat.mod_lt j pt) ⟨Nat.pos_of_ne_zero ne,w⟩
    exact ⟨j/t,Nat.div_le_self _ _,by rw [← pow_mul,Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero z)]⟩
  · refine ⟨2,by norm_num,⟨2,1,by decide,by norm_num⟩,fun j g => ?_⟩
    have z : j = 0 := by by_contra! ne; exact h ⟨j,Nat.pos_of_ne_zero ne,g⟩
    exact ⟨0,Nat.zero_le _,by simp [z]⟩

/-- A large index in a rational-ratio block forces a high integer power. -/
theorem power {q : ℝ} {x y j : ℕ} (hq : 1 < q) (hr : Frac q)
    (e : (x:ℝ)*q^j = y) : ∃ a : ℕ, 2 ≤ a ∧ a^j ∣ y := by
  obtain ⟨u,v,hv,r⟩ := hr
  obtain ⟨a,b,c,ea,eb⟩ := Nat.exists_coprime u v
  have hb : 0 < b := Nat.pos_of_mul_pos_right (eb ▸ hv : 0 < b*Nat.gcd u v)
  have hg : (0:ℝ) < Nat.gcd u v := by exact_mod_cast Nat.gcd_pos_of_pos_right _ hv
  have rel : q*b = a := by
    apply mul_right_cancel₀ hg.ne'
    rw [mul_assoc,← Nat.cast_mul,← Nat.cast_mul,← ea,← eb,r]
  have ab : b < a := by
    have pos : (0:ℝ) < b := by exact_mod_cast hb
    have : (b:ℝ) < a := by rw [← rel]; nlinarith
    exact_mod_cast this
  have z : y*b^j = x*a^j := by
    have t : (y:ℝ)*(b:ℝ)^j = (x:ℝ)*(a:ℝ)^j := by rw [← e,mul_assoc,← mul_pow,rel]
    exact_mod_cast t
  refine ⟨a,by omega,(c.pow j j).dvd_of_dvd_mul_right ?_⟩
  rw [z]
  exact dvd_mul_left _ _

/-- Replace one real GP by a rational GP simultaneously for all its integer hits.
The new indices are at most the old ones. -/
theorem replace (u q : ℝ) (hq : 1 < q) :
    ∃ p : ℝ × ℝ, (0 < p.1 ∧ 1 < p.2) ∧ RationalPair p ∧
      ∀ (x i : ℕ), 0 < x → u*q^i = x →
        ∃ j ≤ i, p.1*p.2^j = x ∧ ∃ a : ℕ, 2 ≤ a ∧ a^j ∣ x := by
  classical
  obtain ⟨r,gt,f,t⟩ := period hq
  by_cases h : ∃ i : ℕ, ∃ x : ℕ, 0 < x ∧ u*q^i = x
  · let l := Nat.find h
    obtain ⟨y,hy,ey⟩ := Nat.find_spec h
    refine ⟨(y,r),⟨by simpa using hy,gt⟩,⟨⟨y,1,by decide,by simp⟩,f⟩,?_⟩
    intro x i hx ei
    have le : l ≤ i := Nat.find_min' h ⟨x,hx,ei⟩
    have g : (y:ℝ)*q^(i-l) = x := by
      change u*q^l = y at ey
      rw [← ey,mul_assoc,← pow_add,Nat.add_sub_of_le le,ei]
    have w : Frac (q^(i-l)) := ⟨x,y,hy,by rwa [mul_comm]⟩
    obtain ⟨j,hj,z⟩ := t _ w
    rw [z] at g
    exact ⟨j,hj.trans (Nat.sub_le _ _),g,power gt f g⟩
  · exact ⟨(1,r),⟨zero_lt_one,gt⟩,⟨one,f⟩,fun x i hx e => False.elim (h ⟨i,x,hx,e⟩)⟩

end
end Padded
