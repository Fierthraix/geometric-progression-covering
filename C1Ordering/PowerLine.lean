import FourPoints

namespace Progress
open Complex

variable {q : ℝ} {z h : ℂ} {a b c : ℕ}

def Line (q : ℝ) (z h : ℂ) (j : ℕ) := z^j = 1+h*((q:ℂ)^j-1)

theorem line_norm {j : ℕ} (f : Line q z h j) :
    normSq z ^ j = 1+2*h.re*(q^j-1)+normSq h*(q^j-1)^2 := by
  unfold Line at f
  rw [← map_pow,f,← ofReal_pow,normSq_apply,normSq_apply]
  simp only [add_re,add_im,sub_re,sub_im,mul_re,mul_im,one_re,one_im,ofReal_re,ofReal_im]
  ring

theorem equal_modulus (hq : 1 < q) (ha : 0 < a) (hb : a < b) (hc : b < c)
    (nz : z ≠ 0) (nh : h ≠ 0) (fa : Line q z h a) (fb : Line q z h b) (fc : Line q z h c) :
    normSq z = q^2 := by
  let p := Real.log (normSq z) / Real.log q
  have pq := zero_lt_one.trans hq
  have pw : q^p = normSq z := by
    refine Real.log_injOn_pos (show 0 < q^p from Real.rpow_pos_of_pos pq p) (show 0 < normSq z from normSq_pos.mpr nz) ?_
    change Real.log (q^p) = Real.log (normSq z)
    rw [Real.log_rpow pq]
    exact div_mul_cancel₀ _ (Real.log_pos hq).ne'
  have f (j : ℕ) (e : Line q z h j) :
      (q^j)^p = normSq h*(q^j)^2+(2*h.re-2*normSq h)*q^j+(1-2*h.re+normSq h) := by
    rw [← Real.rpow_natCast_mul pq.le,mul_comm (j:ℝ),Real.rpow_mul_natCast pq.le,pw,line_norm e]
    ring
  have g := power_quadratic (normSq_pos.mpr nh) (pow_pos pq 0)
    (pow_lt_pow_right₀ hq ha) (pow_lt_pow_right₀ hq hb) (pow_lt_pow_right₀ hq hc)
    (f 0 (by simp [Line])) (f _ fa) (f _ fb) (f _ fc)
  rw [← pw,g]
  norm_cast

theorem fixed_slope (hq : 1 < q) (ha : 0 < a) (hb : a < b)
    (fa : Line q z h a) (fb : Line q z h b) (eq : normSq z = q^2) : z^a = (q:ℂ)^a := by
  have one (j : ℕ) (hj : 0 < j) (ff : Line q z h j) :
      2*(h.re-1)+(normSq h-1)*(q^j-1) = 0 := by
    have e := line_norm ff
    rw [eq,← pow_mul,Nat.mul_comm,pow_mul] at e
    apply mul_left_cancel₀ (sub_ne_zero.mpr (one_lt_pow₀ hq hj.ne').ne')
    linear_combination -e
  have ea := one a ha fa
  have eb := one b (ha.trans hb) fb
  have m : normSq h = 1 := by
    apply sub_eq_zero.mp
    apply mul_left_cancel₀ (sub_ne_zero.mpr (pow_lt_pow_right₀ hq hb).ne)
    linear_combination ea - eb
  have r : h.re = 1 := by rw [m] at ea; linarith
  rw [normSq_apply,r] at m
  have o : h = 1 := Complex.ext r (show h.im = 0 by nlinarith)
  unfold Line at fa
  rw [fa,o]
  ring

end Progress
