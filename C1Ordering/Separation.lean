import APCount
namespace First.Spectrum
open Finset Filter Topology ReverseCover Real
noncomputable section

theorem sqrt_cost (a b : ℕ) :
    Tendsto (fun n : ℕ => ((a+b*n).sqrt:ℝ) / n) atTop (𝓝 0) := by
  have t := (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop (√((a:ℝ)+b))
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ t
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  let k := (a+b*n).sqrt
  have v : (k:ℝ)^2 ≤ a + b*(n:ℝ) := by rw [sq]; exact_mod_cast Nat.sqrt_le (a+b*n)
  have r : (k:ℝ) ≤ √((a:ℝ)+b)*√(n:ℝ) := by
    rw [← sqrt_mul (by positivity)]
    apply (le_sqrt (by positivity) (by positivity)).mpr
    linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) a)]
  change (k:ℝ)/n ≤ √((a:ℝ)+b)/√(n:ℝ)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have u := mul_le_mul_of_nonneg_right r (sqrt_nonneg (n:ℝ))
  rw [mul_assoc,← sq,sq_sqrt (by positivity)] at u
  exact u

theorem separate {a b : ℕ} {d w : ℝ} (pa : 0 < a) (pb : 0 < b) (co : a.Coprime b)
    (hd : 0 < d) (h : ∀ n, squares b n ≤ w) :
    (1-w)/2 ≤ liminf (rate ((a:ℝ)/b) d) atTop := by
  have t : Tendsto (fun n : ℕ => (1-w-((a+b*n).sqrt:ℝ)/n)/2) atTop (𝓝 ((1-w)/2)) := by
    simpa only [sub_zero] using ((sqrt_cost a b).const_sub (1-w)).div_const 2
  rw [← t.liminf_eq]
  apply liminf_le_liminf _ t.isBoundedUnder_ge
    (ratio_bound (by positivity) hd).isCoboundedUnder_ge
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have g : (n:ℝ) ≤ 2*count ((a:ℝ)/b) d n + ((lost a b n).card:ℝ) := by
    exact_mod_cast ap_lower pa pb co hd n
  have r := loss_bound (b:=b) pa n
  have u := mul_le_mul_of_nonneg_left (h (a+b*n).sqrt) (Nat.cast_nonneg (α:=ℝ) n)
  unfold rate
  field_simp
  linarith

theorem denominator_gap {a b : ℕ} {d : ℝ} (pa : 0 < a) (pb : 1 < b) (co : a.Coprime b)
    (hd : 0 < d) : 3/8 ≤ liminf (rate ((a:ℝ)/b) d) atTop ∧
    (1-1/(b:ℝ))/2 ≤ liminf (rate ((a:ℝ)/b) d) atTop := by
  have p : 0 < b := by omega
  exact ⟨(by convert separate pa p co hd (quarter pb) using 1; norm_num),
    separate pa p co hd (general p)⟩

end
end First.Spectrum

