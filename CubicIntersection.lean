import Intersections

namespace Progress
open Polynomial

theorem different_modulus {q β : ℝ} {z : ℂ} {d : ℕ} (hq : 1 < q)
    (e : q^d = β) (hz : IsConjRoot ℚ (β:ℂ) z) (ne : ‖z‖ ≠ β) : ¬ Radical q := by
  rintro ⟨k,hk,r,hr⟩
  have f : β^k = (r:ℝ)^d := by rw [← e,← pow_mul,Nat.mul_comm,pow_mul,hr]
  have p : aeval (β:ℂ) (X^k-C (r^d) : ℚ[X]) = 0 := by
    rw [map_sub,map_pow,aeval_X,aeval_C]
    change (β:ℂ)^k-((r^d:ℚ):ℂ) = 0
    exact_mod_cast sub_eq_zero.mpr f
  have g := aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.dvd ℚ _ p) hz.aeval_eq_zero
  rw [map_sub,map_pow,aeval_X,aeval_C] at p g
  have eq := congrArg norm ((sub_eq_zero.mp g).trans (sub_eq_zero.mp p).symm)
  have hb : 0 ≤ β := by rw [← e]; exact pow_nonneg (zero_le_one.trans hq.le) _
  rw [norm_pow,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hb] at eq
  exact ne ((pow_left_inj₀ (norm_nonneg _) hb hk.ne').mp eq)

/-- The proposed bound in the cubic exception of Dubickas and Jankauskas.
One conjugate of different modulus suffices, in any algebraic degree. -/
theorem cubic_bound {q β u : ℝ} {z : ℂ} {d : ℕ} (hu : 0 < u) (hq : 1 < q)
    (e : q^d = β) (hz : IsConjRoot ℚ (β:ℂ) z) (ne : ‖z‖ ≠ β)
    (v D : ℝ) : (GP u q ∩ AP v D).encard ≤ 3 :=
  intersection hu hq (different_modulus hq e hz ne) v D

end Progress
