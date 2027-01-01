import Mass
namespace First.Shell
open Finset Real ReverseCover Filter Asymptotics

def ceilingZ (Y k : ℕ) := Y * scaleL Y ^ (2*k)
def cap (Y k : ℕ) := (Nat.log 2 Y + 1) * (k+3)
noncomputable def constant (k : ℕ) : ℝ := (8:ℝ)^k*log 4 + (2*k*log 4)^(2*k)*log 4 + 1/2

variable {Y : ℕ}

theorem ceiling_ge (hy : 4 ≤ Y) (k : ℕ) : Y ≤ ceilingZ Y k :=
  Nat.le_mul_of_pos_right _ (pow_pos (scale_bounds hy).1 _)

theorem step_error (hy : 4 ≤ Y) (k : ℕ) :
    log 4/(ceilingZ Y k * log (ceilingZ Y k)) ≤
      (8:ℝ)^k*log 4/(Y*(log Y)^(k+1)) := by
  have y : (1:ℝ) < Y := by exact_mod_cast (show 1 < Y by omega)
  have py : (0:ℝ) < Y := by linarith
  have z : (Y:ℝ) ≤ ceilingZ Y k := by exact_mod_cast ceiling_ge hy k
  have t := log_pos y
  have u := log_le_log py z
  have g := pow_le_pow_left₀ t.le (scale_bounds hy).2.2 k
  rw [mul_pow,← pow_mul] at g
  have r : (Y:ℝ)*(log Y)^(k+1) ≤ 8^k*(ceilingZ Y k * log (ceilingZ Y k)) := by
    rw [pow_succ]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul g u t.le (by positivity)) py.le).trans_eq ?_
    simp only [ceilingZ,Nat.cast_mul,Nat.cast_pow]
    ring
  have w := log_pos (y.trans_le z)
  have z0 := py.trans_le z
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_le_mul_of_nonneg_left r (log_pos (by norm_num : (1:ℝ)<4)).le]

theorem shell_error (hy : 4 ≤ Y) (k : ℕ) :
    mass (between Y (ceilingZ Y k))^(2*k)*squares (between Y (ceilingZ Y k))/2 ≤
    (2*k*log 4)^(2*k)*log 4/(Y*(log Y)^(k+1)) := by
  have y : (1:ℝ) < Y := by exact_mod_cast (show 1 < Y by omega)
  have l := log_pos y
  have t := log_pos (by norm_num : (1:ℝ)<4)
  let D := between Y (ceilingZ Y k)
  have i : mass D ≤ (2*k*log 4)*(scaleL Y:ℝ)/log Y := by
    refine (mass_power (by omega : 1 < Y) (scale_bounds hy).1 (2*k)).trans_eq ?_
    push_cast
    ring
  have j : mass D ^ 2 ≤ (2*k*log 4)^2/log Y := by
    refine (pow_le_pow_left₀ (mass_nonneg D) i 2).trans ?_
    rw [div_pow,mul_pow]
    refine (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (scale_bounds hy).2.1 (sq_nonneg (2*k*log 4))) (sq_nonneg _)).trans_eq ?_
    field_simp
  have w : mass D ^ (2*k) ≤ (2*k*log 4)^(2*k)/(log Y)^k := by
    rw [pow_mul,pow_mul]
    exact (pow_le_pow_left₀ (sq_nonneg _) j k).trans_eq (div_pow _ _ _)
  have s : squares D ≤ 2*log 4/(Y*log Y) := prime_tail (by omega) (ceiling_ge hy k)
  refine (div_le_div_of_nonneg_right (mul_le_mul w s (squares_nonneg D) (by positivity))
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  rw [pow_succ]
  field_simp

theorem cap_error (hy : 4 ≤ Y) (k : ℕ) :
    (Y:ℝ)/2^cap Y k/2 ≤ (1/2)/(Y*(log Y)^(k+1)) := by
  have y : (1:ℝ) < Y := by exact_mod_cast (show 1 < Y by omega)
  have l := log_pos y
  have z : (Y:ℝ) ≤ 2^(Nat.log 2 Y+1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) Y).le
  have t := pow_le_pow_left₀ (Nat.cast_nonneg _) z (k+3)
  have v : log Y ≤ (Y:ℝ) := by linarith [log_le_sub_one_of_pos (by linarith : (0:ℝ)<Y)]
  have e : (Y:ℝ)^2 * (log Y)^(k+1) ≤ 2^cap Y k := by
    rw [cap,pow_mul]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ l.le v (k+1))
      (sq_nonneg (Y:ℝ))).trans ((le_of_eq (by ring)).trans t)
  field_simp
  linarith

noncomputable def accelerated (Y k : ℕ) : ℚ :=
  estimate Y (ceilingZ Y k) (cap Y k) (2*k)

/-- Any fixed extra power of log in the error, using a joint class with
at most 2k+1 prime factors from the band, counted with multiplicity. -/
theorem arbitrary_log_gain (hy : 4 ≤ Y) (k : ℕ) :
    |(accelerated Y k:ℝ) - C₁| ≤ constant k / (Y*(log Y)^(k+1)) := by
  unfold accelerated
  refine (estimate_error (by omega : 1 < Y) (ceiling_ge hy k) _ _).trans ?_
  simp only [constant,add_div]
  linarith [step_error hy k,shell_error hy k,cap_error hy k]

theorem accelerated_source (k : ℕ) :
    (fun Y : ℕ => (accelerated Y k:ℝ) - sInf Source.values) =O[atTop]
      (fun Y : ℕ => (1:ℝ)/(Y*(log Y)^(k+1))) := by
  rw [Source.all_values,isBigO_iff]
  refine ⟨constant k,?_⟩
  filter_upwards [eventually_ge_atTop (4:ℕ)] with Y hy
  have l := log_pos (by exact_mod_cast (show 1 < Y by omega) : (1:ℝ) < Y)
  rw [Real.norm_eq_abs,norm_of_nonneg (by positivity : 0 ≤ (1:ℝ)/(Y*(log Y)^(k+1)))]
  exact (arbitrary_log_gain hy k).trans_eq (by ring)

end First.Shell
