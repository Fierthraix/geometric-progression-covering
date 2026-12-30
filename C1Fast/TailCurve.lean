import RoughFibres

namespace ReverseCover
open Real
noncomputable section

def Q (h k u : ℝ) := u^2+2*h*u+k
def curve (h k t : ℝ) := log (Q h k (exp t))
def slope (h k u : ℝ) := (2*u^2+2*h*u)/Q h k u

theorem cutoff (h k : ℝ) (hk : 0 < k) :
    ∃ T : ℝ, 0 < T ∧ (∀ u > T, 0 < Q h k u) ∧
      ∀ u > T, ∀ v > u, slope h k u ≠ slope h k v := by
  obtain ⟨T,p,r,s⟩ : ∃ T : ℝ, 0 < T ∧ -2*h < T ∧ (h < 0 → 2*k/(-h) < T) := by
    refine ⟨max 0 (max (-2*h) (2*k/(-h)))+1,?_,?_,?_⟩
    · linarith [le_max_left 0 (max (-2*h) (2*k/(-h)))]
    · linarith [le_max_right 0 (max (-2*h) (2*k/(-h))),le_max_left (-2*h) (2*k/(-h))]
    · intro _
      linarith [le_max_right 0 (max (-2*h) (2*k/(-h))),le_max_right (-2*h) (2*k/(-h))]
  have pos (u : ℝ) (hu : T < u) : 0 < Q h k u := by
    unfold Q
    nlinarith [mul_pos (p.trans hu) (show 0 < u+2*h by linarith)]
  refine ⟨T,p,pos,?_⟩
  intro u hu v hv eq
  unfold slope at eq
  have d := (div_eq_div_iff (pos _ hu).ne' (pos _ (hu.trans hv)).ne').mp eq
  unfold Q at d
  have same : h*u*v+k*(u+v)+h*k = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) (sub_ne_zero.mpr hv.ne))
    linear_combination d
  have pu := p.trans hu
  have pv := pu.trans hv
  rcases lt_or_ge h 0 with neg|hpos
  · have su := (div_lt_iff₀ (neg_pos.mpr neg)).mp ((s neg).trans hu)
    have sv := (div_lt_iff₀ (neg_pos.mpr neg)).mp (((s neg).trans hu).trans hv)
    linarith [mul_lt_mul_of_pos_right su pv,mul_lt_mul_of_pos_right sv pu,mul_neg_of_neg_of_pos neg hk]
  · have : 0 < h*u*v+k*(u+v)+h*k := by positivity
    exact this.ne' same

theorem curve_deriv (h k t : ℝ) (p : 0 < Q h k (exp t)) :
    HasDerivAt (curve h k) (slope h k (exp t)) t := by
  have e := Real.hasDerivAt_exp t
  have g : HasDerivAt (fun t => Q h k (exp t)) (2*(exp t)^2+2*h*exp t) t := by
    convert (((e.pow 2).add (e.const_mul (2*h))).add_const k) using 1
    · rfl
    · norm_num; ring
  exact g.log p.ne'

theorem noncollinear (h k : ℝ) (hk : 0 < k) :
    ∃ T : ℝ, 0 < T ∧ ∀ x y z : ℝ, T < x → x < y → y < z →
      (curve h k (log z)-curve h k (log x))*(log y-log x) ≠
      (curve h k (log y)-curve h k (log x))*(log z-log x) := by
  obtain ⟨T,p,pos,inj⟩ := cutoff h k hk
  refine ⟨T,p,?_⟩
  intro x y z tx xy yz eq
  have px := p.trans tx
  have a := Real.log_lt_log px xy
  have b := Real.log_lt_log (px.trans xy) yz
  let m := (curve h k (log y)-curve h k (log x))/(log y-log x)
  let f := fun t => curve h k t - curve h k (log x)-m*(t-log x)
  have den := (sub_pos.mpr a).ne'
  have fy : f (log y) = 0 := by unfold f m; rw [div_mul_cancel₀ _ den,sub_self]
  have fz : f (log z) = 0 := by unfold f m; field_simp; linear_combination eq
  have fx : f (log x) = 0 := by simp [f]
  have der (t : ℝ) (ht : log x ≤ t) : HasDerivAt f (slope h k (exp t)-m) t := by
    have pt : T < exp t := tx.trans_le (by simpa [exp_log px] using Real.exp_le_exp.mpr ht)
    have g := ((curve_deriv h k t (pos _ pt)).sub_const (curve h k (log x))).sub
      (((hasDerivAt_id' t).sub_const (log x)).const_mul m)
    rw [mul_one] at g
    exact g
  have bet (r s : ℝ) (h1 : log x ≤ r) (h2 : r < s) (hr : f r = 0) (hs : f s = 0) :
      ∃ u ∈ Set.Ioo r s, slope h k (exp u)-m = 0 :=
    exists_hasDerivAt_eq_zero (f' := fun u => slope h k (exp u)-m) h2
      (fun t ht => (der t (h1.trans ht.1)).continuousAt.continuousWithinAt) (hr.trans hs.symm)
      (fun t ht => der t (h1.trans ht.1.le))
  obtain ⟨u,⟨xu,uy⟩,du⟩ := bet _ _ le_rfl a fx fy
  obtain ⟨v,⟨yv,_⟩,dv⟩ := bet _ _ a.le b fy fz
  have tu : T < exp u := tx.trans (by simpa [exp_log px] using Real.exp_lt_exp.mpr xu)
  exact inj _ tu _ (Real.exp_lt_exp.mpr (uy.trans yv)) ((sub_eq_zero.mp du).trans (sub_eq_zero.mp dv).symm)

end
end ReverseCover
