import BitBound
namespace First.Tiles
open Finset Filter Topology Real Asymptotics
noncomputable section

def sizePrices (n : ℕ) : Set ℝ :=
  {x | ∃ S : Targets, Tile S ∧ S.card ≤ n ∧ x = (price S:ℝ)}
def bestSize (n : ℕ) := sInf (sizePrices n)
def scaleSize (n : ℕ) := log n * (log (log n))^2

theorem size_bounds : ∀ᶠ n : ℕ in atTop,
    1/(5160000000*scaleSize n) ≤ bestSize n - sInf Source.values ∧
      bestSize n - sInf Source.values ≤ 1024*(log 4+1)/scaleSize n := by
  have tk : Tendsto (fun n => bits n + 1) atTop atTop :=
    tendsto_atTop_mono' _ (Eventually.of_forall fun _ => Nat.le_succ _) bits_limit
  filter_upwards [tk.eventually cardinal_low,groups_limit.eventually cardinal_high,bit_scale,
    eventually_ge_atTop (2:ℕ),groups_limit.eventually (eventually_ge_atTop 1)]
    with n low high v p gj
  let k := bits n+1
  let j := groups n
  have l := log_pos (by exact_mod_cast p : (1:ℝ) < n)
  obtain ⟨z,lp,lj,e,u⟩ := v
  have q : 0 < j := gj
  have r : 0 < k := Nat.succ_pos _
  have sn : 0 < scaleSize n := mul_pos l (pow_pos z 2)
  obtain ⟨S,t,m,b⟩ := high
  have cap : 2^(16*j) ≤ n :=
    (Nat.pow_le_pow_right (by decide : (0:ℕ)<2) (Nat.mul_div_le (bits n) 16)).trans
      (Nat.pow_log_le_self 2 (by omega))
  have w : (price S:ℝ) ∈ sizePrices n := ⟨S,t,m.trans cap,rfl⟩
  have d : BddBelow (sizePrices n) := by
    refine ⟨sInf Source.values,?_⟩
    rintro _ ⟨T,a,_,rfl⟩
    exact (strict a).le
  constructor
  · rw [le_sub_iff_add_le,bestSize]
    apply le_csInf ⟨_,w⟩
    rintro _ ⟨T,a,h,rfl⟩
    rw [← le_sub_iff_add_le]
    have f : n < 2^k := Nat.lt_pow_succ_log_self (by decide) _
    refine le_trans ?_ (low T a (h.trans f.le))
    apply one_div_le_one_div_of_le (by positivity)
    change 430000000*(k:ℝ)*(log k)^2 ≤ 5160000000*scaleSize n
    unfold scaleSize
    linarith
  refine ((sub_le_sub (csInf_le d w) le_rfl).trans b).trans ?_
  change 8*(log 4+1)/((j:ℝ)*(log j)^2) ≤ _
  rw [div_le_div_iff₀ (by positivity) sn]
  unfold scaleSize
  linarith [mul_le_mul_of_nonneg_left u
    (show 0 ≤ log 4 + 1 by linarith [log_nonneg (by norm_num : (1:ℝ) ≤ 4)])]

theorem cardinal_theta :
    (fun n : ℕ => bestSize n - sInf Source.values) =Θ[atTop]
      (fun n : ℕ => (1:ℝ)/(log n*(log (log n))^2)) := by
  refine ⟨isBigO_iff.mpr ⟨1024*(log 4+1),?_⟩,isBigO_iff.mpr ⟨5160000000,?_⟩⟩
  · filter_upwards [size_bounds] with n b
    have z : 0 ≤ scaleSize n := mul_nonneg (log_natCast_nonneg n) (sq_nonneg _)
    have a := (show (0:ℝ) ≤ 1/(5160000000*scaleSize n) by positivity).trans b.1
    change ‖bestSize n - sInf Source.values‖ ≤ 1024*(log 4+1) * ‖(1:ℝ)/scaleSize n‖
    rw [norm_of_nonneg a,norm_of_nonneg (by positivity : 0 ≤ (1:ℝ)/scaleSize n)]
    exact b.2.trans_eq (by ring)
  · filter_upwards [size_bounds] with n b
    have z : 0 ≤ scaleSize n := mul_nonneg (log_natCast_nonneg n) (sq_nonneg _)
    have a := (show (0:ℝ) ≤ 1/(5160000000*scaleSize n) by positivity).trans b.1
    change ‖(1:ℝ)/scaleSize n‖ ≤ 5160000000 * ‖bestSize n - sInf Source.values‖
    rw [norm_of_nonneg a,norm_of_nonneg (by positivity : 0 ≤ (1:ℝ)/scaleSize n)]
    exact le_trans (le_of_eq (by ring : (1:ℝ)/scaleSize n =
      5160000000*(1/(5160000000*scaleSize n)))) (mul_le_mul_of_nonneg_left b.1 (by norm_num))

end
end First.Tiles

