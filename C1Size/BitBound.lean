import CutSize
namespace First.Tiles
open Finset Filter Topology Real

theorem cardinal_high : ∀ᶠ k : ℕ in atTop, ∃ S : Targets, Tile S ∧ S.card ≤ 2^(16*k) ∧
    (price S:ℝ) - sInf Source.values ≤ 8*(log 4+1)/((k:ℝ)*(log k)^2) := by
  filter_upwards [eventually_ge_atTop (6:ℕ),short_spec,short_count,log_large] with k hk s m l
  obtain ⟨i,b,u⟩ := s
  have z : 0 < log (k:ℝ) := by linarith
  have p : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have a := log_le_log p (show (k:ℝ) ≤ short k by exact_mod_cast i)
  have c : 0 < short k := by omega
  have d : 0 < log (short k) := z.trans_le a
  have h : (short k:ℝ) ≤ (k:ℝ)^2 := by
    linarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos p) p.le]
  refine ⟨_,divisor_tile (cut_pos (short k)),count_bits m (by exact_mod_cast h) (by omega),?_⟩
  refine (cut_error (show 6 ≤ short k by omega)).trans ?_
  have v := mul_le_mul b a z.le (Nat.cast_nonneg (α:=ℝ) (short k))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_le_mul_of_nonneg_left v
    (show 0 ≤ log 4 + 1 by linarith [log_nonneg (by norm_num : (1:ℝ) ≤ 4)])]

def bits (n : ℕ) := Nat.log 2 n
def groups (n : ℕ) := bits n / 16

theorem bits_limit : Tendsto bits atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [eventually_ge_atTop (2^k:ℕ)] with n hn
  exact Nat.le_log_of_pow_le (by decide) hn

theorem groups_limit : Tendsto groups atTop atTop :=
  (Nat.tendsto_div_const_atTop (show 16 ≠ 0 by decide)).comp bits_limit

theorem bit_scale : ∀ᶠ n : ℕ in atTop,
    let k := bits n + 1
    let j := groups n
    0 < log (log n) ∧ 0 < log (k:ℝ) ∧ 0 < log (j:ℝ) ∧
    (k:ℝ)*(log k)^2 ≤ 12*log n*(log (log n))^2 ∧
    log n*(log (log n))^2 ≤ 128*j*(log j)^2 := by
  filter_upwards [groups_limit.eventually (eventually_ge_atTop 32),log_large,
    eventually_ge_atTop (2:ℕ)] with n h l p
  let k := bits n + 1
  let j := groups n
  have r : (32:ℝ) ≤ j := by exact_mod_cast h
  have g : k ≤ 32*j := by
    change 32 ≤ bits n / 16 at h
    change bits n + 1 ≤ 32*(bits n/16)
    omega
  have f : 1 < k := by unfold k; have : 0 < bits n := Nat.log_pos (by decide) p; omega
  have z : 0 < log (log n) := log_pos (by linarith)
  have lp : 0 < log (k:ℝ) := log_pos (by exact_mod_cast f)
  have lj : 0 < log (j:ℝ) := log_pos (by linarith)
  have e : (k:ℝ) ≤ 3*log n := by
    have a : (2:ℝ)^(bits n) ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
    have b := log_le_log (by positivity) a
    rw [log_pow] at b
    have c := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2))
      (Nat.cast_nonneg (α:=ℝ) (bits n))
    unfold k
    push_cast
    linarith
  have u : log n ≤ 32*j := by
    have a : (n:ℝ) < 2^k := by exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1<2) n
    have b := log_le_log (by positivity) a.le
    rw [log_pow] at b
    have c := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2))
      (Nat.cast_nonneg (α:=ℝ) k)
    have d : (k:ℝ) ≤ 32*j := by exact_mod_cast g
    linarith
  have v := log_le_log (by positivity : (0:ℝ)<k) (show (k:ℝ) ≤ (log n)^2 by nlinarith)
  have w := log_le_log (by linarith : 0 < log n) (show log n ≤ (j:ℝ)^2 by nlinarith)
  rw [log_pow] at v w
  norm_num at v w
  refine ⟨z,lp,lj,?_,?_⟩
  · exact (mul_le_mul e (pow_le_pow_left₀ lp.le v 2) (sq_nonneg _)
      (by linarith)).trans_eq (by ring)
  · exact (mul_le_mul u (pow_le_pow_left₀ z.le w 2) (sq_nonneg _)
      (by positivity)).trans_eq (by ring)

end First.Tiles

