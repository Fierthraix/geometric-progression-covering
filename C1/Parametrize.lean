import IntegerLimit

namespace IntegralGP
noncomputable section

/-- An arbitrary real ratio leads to exactly the same class of integer blocks. -/
theorem parametrize {k : ℕ} (hk : 2 ≤ k) (f : ℕ → ℕ) :
    (0 < f 0 ∧ ∃ q : ℝ, 1 < q ∧ ∀ j < k, (f j:ℝ) = f 0*q^j) ↔
      ∃ p, Valid p ∧ ∀ j < k, f j = term p k j := by
  constructor
  · rintro ⟨h,q,hq,hf⟩
    obtain ⟨a,b,c,ea,eb⟩ := Nat.exists_coprime (f 1) (f 0)
    let g := Nat.gcd (f 1) (f 0)
    have hg : (0:ℝ) < g := by exact_mod_cast Nat.gcd_pos_of_pos_right _ h
    have hb : 0 < b := Nat.pos_of_mul_pos_right (eb ▸ h : 0 < b*g)
    have pos : (0:ℝ) < b := by exact_mod_cast hb
    have e : (a:ℝ)*g = b*g*q := by
      calc
        _ = (f 1:ℝ) := by exact_mod_cast ea.symm
        _ = f 0*q := by simpa using hf 1 hk
        _ = _ := by rw [eb,Nat.cast_mul]
    have eq : q = (a:ℝ)/b := by
      apply (eq_div_iff pos.ne').mpr
      apply mul_right_cancel₀ hg.ne'
      linarith
    have gt : b < a := by
      rw [eq] at hq
      exact_mod_cast (one_lt_div pos).mp hq
    have power (j : ℕ) (hj : j < k) : f j*b^j = f 0*a^j := by
      have t := hf j hj
      rw [eq,div_pow,← mul_div_assoc] at t
      exact_mod_cast (eq_div_iff (by positivity : (b:ℝ)^j ≠ 0)).mp t
    have dvd : b^(k-1) ∣ f 0 := by
      apply (c.symm.pow (k-1) (k-1)).dvd_of_dvd_mul_right
      rw [← power (k-1) (by omega)]
      exact dvd_mul_left _ _
    obtain ⟨d,hd⟩ := dvd
    have pd : 0 < d := Nat.pos_of_mul_pos_left (hd ▸ h : 0 < b^(k-1)*d)
    refine ⟨⟨d,a,b⟩,⟨pd,hb,gt⟩,?_⟩
    intro j hj
    apply Nat.eq_of_mul_eq_mul_right (pow_pos hb j)
    rw [power j hj,hd]
    change b^(k-1)*d*a^j = d*a^j*b^(k-1-j)*b^j
    rw [mul_assoc (d*a^j),← pow_add,Nat.sub_add_cancel (by omega : j ≤ k-1)]
    ring
  · rintro ⟨p,⟨hd,hb,ha⟩,e⟩
    have pos : (0:ℝ) < p.b := by exact_mod_cast hb
    refine ⟨?_,(p.a:ℝ)/p.b,(one_lt_div pos).mpr (by exact_mod_cast ha),?_⟩
    · rw [e 0 (by omega)]
      unfold term
      positivity
    · intro j hj
      rw [e j hj,e 0 (by omega)]
      simp only [term,Nat.cast_mul,Nat.cast_pow,pow_zero,mul_one,Nat.sub_zero,
        div_pow,← mul_div_assoc]
      apply (eq_div_iff (by positivity : (p.b:ℝ)^j ≠ 0)).mpr
      rw [mul_assoc ((p.d:ℝ)*(p.a:ℝ)^j),← pow_add,Nat.sub_add_cancel (by omega : j ≤ k-1)]
      ring

end
end IntegralGP
