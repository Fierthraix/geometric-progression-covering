import DivisorGrowth

namespace First.Spectrum
open Finset

def quad (b x : ℕ) := x*(x+b)

theorem quad_strict (b : ℕ) : StrictMono (quad b) := by
  intro x y h
  unfold quad
  exact Nat.mul_lt_mul_of_lt_of_lt h (Nat.add_lt_add_right h b)

theorem chord {b k h u v x y : ℤ}
    (e : k*(x*(x+b)) = h*(y*(y+b)))
    (e' : k*((x+u)*(x+u+b)) = h*((y+v)*(y+v+b))) :
    k*(h*v^2-k*u^2)*(2*x+b+u)^2 =
      h*v^2*((k-h)*b^2-k*u^2+h*v^2) := by
  have l : k*u*(2*x+b+u) = h*v*(2*y+b+v) := by linear_combination e' - e
  have r : k*(2*x+b+u)^2-h*(2*y+b+v)^2 = (k-h)*b^2-k*u^2+h*v^2 := by
    linear_combination 2*e + 2*e'
  linear_combination (h*v^2)*r - (k*u*(2*x+b+u)+h*v*(2*y+b+v))*l

theorem fixed_step {b k h u v x y z w : ℕ} (pb : 0 < b) (pk : 0 < k) (ph : 0 < h)
    (ne : k ≠ h) (pv : 0 < v)
    (e : k*quad b x = h*quad b y) (e' : k*quad b (x+u) = h*quad b (y+v))
    (f : k*quad b z = h*quad b w) (f' : k*quad b (z+u) = h*quad b (w+v)) :
    x = z := by
  have a := chord (b:=b) (k:=k) (h:=h) (x:=x) (y:=y) (u:=u) (v:=v)
    (by exact_mod_cast e) (by exact_mod_cast e')
  have r := chord (b:=b) (k:=k) (h:=h) (x:=z) (y:=w) (u:=u) (v:=v)
    (by exact_mod_cast f) (by exact_mod_cast f')
  have c : (h:ℤ)*v^2-k*u^2 ≠ 0 := by
    intro l
    have zh : (k:ℤ)-h ≠ 0 := by omega
    have nz : (h:ℤ)*v^2*((k-h)*b^2) ≠ 0 := by positivity
    rw [l,mul_zero,zero_mul,sub_add,sub_eq_zero.mp l,sub_self,sub_zero] at a
    rw [sub_eq_zero.mp l] at nz
    exact nz a.symm
  have eq := mul_left_cancel₀ (mul_ne_zero (by positivity) c) (a.trans r.symm)
  have g := (sq_eq_sq_iff_eq_or_eq_neg.mp eq)
  omega

end First.Spectrum
