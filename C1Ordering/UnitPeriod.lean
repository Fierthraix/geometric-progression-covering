import Enclosure

namespace First.Spectrum
open Finset Progress ReverseCover

def UnitFrac (b : ℕ) (r : ℝ) :=
  ∃ P Q : ℕ, 0 < P ∧ 0 < Q ∧ P.Coprime b ∧ Q.Coprime b ∧ P ≡ Q [MOD b] ∧ r*Q = P

variable {b : ℕ} {r s q : ℝ}

theorem divide (h : UnitFrac b (r*s)) (g : UnitFrac b s) : UnitFrac b r := by
  obtain ⟨P,Q,p,a,x,y,m,e⟩ := h
  obtain ⟨U,V,u,c,i,j,n,f⟩ := g
  refine ⟨P*V,U*Q,Nat.mul_pos p c,Nat.mul_pos u a,x.mul_left j,i.mul_left y,
    (m.mul n.symm).trans (by rw [mul_comm Q]),?_⟩
  rw [Nat.cast_mul,Nat.cast_mul,← f,← e]
  ring

theorem power (h : UnitFrac b s) (k : ℕ) : UnitFrac b (s^k) := by
  obtain ⟨P,Q,p,a,x,y,m,e⟩ := h
  exact ⟨P^k,Q^k,pow_pos p _,pow_pos a _,x.pow_left _,y.pow_left _,m.pow _,
    by rw [Nat.cast_pow,Nat.cast_pow,← mul_pow,e]⟩

theorem period {x : ℕ} (hq : 1 < q) (px : 0 < x) (cx : x.Coprime b)
    (ex : ∃ j : ℕ, 0 < j ∧ UnitFrac b (q^j)) :
    ∃ P Q : ℕ, 0 < Q ∧ Q < P ∧ P.Coprime b ∧ P ≡ Q [MOD b] ∧
    ∃ m : ℕ, 0 < m ∧ ∀ y j : ℕ, y ≡ x [MOD b] → (x:ℝ)*q^j = y →
      m ∣ j ∧ P^(j/m) ∣ y := by
  classical
  let m := Nat.find ex
  obtain ⟨pm,P,Q,pp,pq,cp,cq,h,e⟩ := Nat.find_spec ex
  change q^m*(Q:ℝ) = P at e
  have gt := one_lt_pow₀ hq pm.ne'
  have v : (Q:ℝ) < P := by
    rw [← e]
    exact lt_mul_of_one_lt_left (by positivity) gt
  obtain ⟨A,B,co,f,g⟩ := Nat.exists_coprime P Q
  let d := P.gcd Q
  have pd : 0 < d := Nat.gcd_pos_of_pos_left _ pp
  have cd := cp.of_dvd_left (Nat.gcd_dvd_left P Q)
  have pos := Nat.pos_of_dvd_of_pos (show B ∣ Q from ⟨d,g⟩) pq
  have l : B < A := by
    apply Nat.lt_of_mul_lt_mul_right (a:=d)
    rw [← f,← g]
    exact_mod_cast v
  have z : A ≡ B [MOD b] := Nat.ModEq.cancel_right_of_coprime cd.symm.gcd_eq_one
    (show A*d ≡ B*d [MOD b] by rw [← f,← g]; exact h)
  have r : q^m * (B:ℝ) = A := by
    apply mul_right_cancel₀ (by exact_mod_cast pd.ne' : (d:ℝ) ≠ 0)
    rw [mul_assoc,← Nat.cast_mul,← Nat.cast_mul,← f,← g,e]
  refine ⟨A,B,pos,l,cp.of_dvd_left (show A ∣ P from ⟨d,f⟩),z,m,pm,?_⟩
  intro y j hxy w
  have py : 0 < y := by
    have : (0:ℝ) < y := by rw [← w]; have := zero_lt_one.trans hq; positivity
    exact_mod_cast this
  have a : UnitFrac b (q^j) := ⟨y,x,py,px,hxy.gcd_eq.trans cx.gcd_eq_one,cx,hxy,by rwa [mul_comm]⟩
  have u : UnitFrac b (q^(j%m)*(q^m)^(j/m)) := by rw [← pow_mul,← pow_add,Nat.mod_add_div]; exact a
  have k := divide u (power (b:=b) ⟨P,Q,pp,pq,cp,cq,h,e⟩ _)
  have t : j%m = 0 := by
    by_contra! ne
    exact Nat.find_min ex (Nat.mod_lt j pm) ⟨Nat.pos_of_ne_zero ne,k⟩
  have dv := Nat.dvd_of_mod_eq_zero t
  refine ⟨dv,(co.pow (j/m) (j/m)).dvd_of_dvd_mul_right ?_⟩
  have rel : (y:ℝ)*(B:ℝ)^(j/m) = x*(A:ℝ)^(j/m) := by
    rw [← w,mul_assoc,← r,mul_pow,← pow_mul,Nat.mul_div_cancel' dv]
  have eq : y*B^(j/m) = x*A^(j/m) := by exact_mod_cast rel
  rw [eq]
  exact dvd_mul_left _ _

end First.Spectrum
