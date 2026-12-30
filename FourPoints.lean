import Conjugates
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Four samples on a strictly positive interval determine the exponent
when a real power agrees with a genuine quadratic. -/
namespace Progress
open Real
variable {f g h : ℝ → ℝ} {w x y z p a b c : ℝ}

theorem between (der : ∀ t, 0 < t → HasDerivAt f (g t) t)
    (hw : 0 < w) (h : w < x) (e : f w = f x) :
    ∃ u, w < u ∧ u < x ∧ g u = 0 := by
  obtain ⟨u,⟨r,s⟩,v⟩ := exists_hasDerivAt_eq_zero (f' := g) h
    (fun t ht => (der t (hw.trans_le ht.1)).continuousAt.continuousWithinAt)
    e (fun t ht => der t (hw.trans ht.1))
  exact ⟨u,r,s,v⟩

theorem twice (d1 : ∀ t, 0 < t → HasDerivAt f (g t) t)
    (d2 : ∀ t, 0 < t → HasDerivAt g (h t) t)
    (hw : 0 < w) (e : w < x) (k : x < y) (l : y < z)
    (p1 : f w = 0) (p2 : f x = 0) (p3 : f y = 0) (p4 : f z = 0) :
    ∃ u v, 0 < u ∧ u < v ∧ h u = 0 ∧ h v = 0 := by
  obtain ⟨r,wr,rx,hr⟩ := between d1 hw e (p1.trans p2.symm)
  obtain ⟨s,xs,sy,hs⟩ := between d1 (hw.trans e) k (p2.trans p3.symm)
  obtain ⟨t,yt,_,ht⟩ := between d1 ((hw.trans e).trans k) l (p3.trans p4.symm)
  obtain ⟨u,ru,us,hu⟩ := between d2 (hw.trans wr) (rx.trans xs) (hr.trans hs.symm)
  obtain ⟨v,sv,_,hv⟩ := between d2 ((hw.trans e).trans xs) (sy.trans yt) (hs.trans ht.symm)
  exact ⟨u,v,(hw.trans wr).trans ru,us.trans sv,hu,hv⟩

theorem power_quadratic (ha : 0 < a)
    (hw : 0 < w) (e : w < x) (k : x < y) (l : y < z)
    (p1 : w^p = a*w^2+b*w+c) (p2 : x^p = a*x^2+b*x+c)
    (p3 : y^p = a*y^2+b*y+c) (p4 : z^p = a*z^2+b*z+c) : p = 2 := by
  let f := fun t : ℝ => t^p-(a*t^2+b*t+c)
  let g := fun t : ℝ => p*t^(p-1)-(2*a*t+b)
  let h := fun t : ℝ => p*(p-1)*t^(p-2)-2*a
  have d1 (t : ℝ) (ht : 0 < t) : HasDerivAt f (g t) t := by
    have d := (Real.hasDerivAt_rpow_const (p := p) (.inl ht.ne')).sub
      ((((hasDerivAt_pow 2 t).const_mul a).add ((hasDerivAt_id' t).const_mul b)).add_const c)
    convert d using 1
    dsimp [g]
    ring
  have d2 (t : ℝ) (ht : 0 < t) : HasDerivAt g (h t) t := by
    have d := ((Real.hasDerivAt_rpow_const (p := p-1) (.inl ht.ne')).const_mul p).sub
      (((hasDerivAt_id' t).const_mul (2*a)).add_const b)
    convert d using 1
    dsimp [h]
    rw [show p-1-1 = p-2 by ring]
    ring
  obtain ⟨u,v,hu,uv,eq,eq'⟩ := twice d1 d2 hw e k l (sub_eq_zero.mpr p1)
    (sub_eq_zero.mpr p2) (sub_eq_zero.mpr p3) (sub_eq_zero.mpr p4)
  unfold h at eq eq'
  have ne : p*(p-1) ≠ 0 := by
    intro zero
    rw [zero] at eq
    linarith
  have same := mul_left_cancel₀ ne ((sub_eq_zero.mp eq).trans (sub_eq_zero.mp eq').symm)
  by_contra bad
  exact uv.ne ((rpow_left_inj hu.le (hu.trans uv).le (sub_ne_zero.mpr bad)).mp same)

end Progress
