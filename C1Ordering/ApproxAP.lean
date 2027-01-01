import Congruent
namespace First.Spectrum
open Filter Topology ReverseCover
noncomputable section

def proxy (M a b n : ℕ) : ℝ := (table M a b (b*n):ℝ)/(2*n)
def approx (Y b : ℕ) : ℝ :=
  let M := modulus Y b
  (numerator M b:ℝ)/(2*((M:ℝ)*M))

theorem truncation {Y a b n : ℕ} {d : ℝ} (y : 0 < Y) (pa : 0 < a) (pb : 0 < b)
    (c : a.Coprime b) (hd : 0 < d) (p : 0 < n) :
    dist (rate ((a:ℝ)/b) d n) (proxy (modulus Y b) a b n) ≤
      (b:ℝ)/Y + ((a:ℝ)+1)/n := by
  let M := modulus Y b
  let f := count ((a:ℝ)/b) d n
  have u : (2*f:ℝ)*Y ≤ ((table M a b (b*n):ℝ)+a+1)*Y + (b:ℝ)*n := by
    have i := Nat.mul_le_mul_right Y ((at_ap_upper pa pb hd n).trans (Nat.add_le_add_right
      (above (b:=b) pa Y n) 1))
    have h : 2*f*Y ≤ (table M a b (b*n)+a+1)*Y + b*n := by
      have j := small_bound Y b (b*n)
      change 2*f*Y ≤ (table M a b (b*n) + (smallLoss Y b (b*n)).card + a + 1)*Y at i
      simp only [add_mul] at i ⊢
      omega
    exact_mod_cast h
  have v : (table M a b (b*n):ℝ)*Y ≤ (2*(f:ℝ)+a)*Y + (b:ℝ)*n := by
    have h : table M a b (b*n)*Y ≤ (2*f+a)*Y + b*n := by
      have i := Nat.mul_le_mul_right Y (below pa c y n)
      rw [add_mul] at i
      exact i.trans (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.add_le_add_right (at_ap pa pb hd) _))
        (large_bound Y (b*n) y))
    exact_mod_cast h
  rw [Real.dist_eq,abs_le]
  change -((b:ℝ)/Y+((a:ℝ)+1)/n) ≤ (f:ℝ)/n - (table M a b (b*n):ℝ)/(2*n) ∧
    (f:ℝ)/n - (table M a b (b*n):ℝ)/(2*n) ≤ _
  constructor <;> field_simp <;> linarith [Nat.cast_nonneg (α:=ℝ) a,
    Nat.cast_nonneg (α:=ℝ) Y,mul_nonneg (Nat.cast_nonneg (α:=ℝ) a) (Nat.cast_nonneg Y)]

theorem proxy_error {a b n : ℕ} (pb : 0 < b) (c : a.Coprime b) (p : 0 < n) (Y : ℕ) :
    dist (proxy (modulus Y b) a b n) (approx Y b) ≤ (numerator (modulus Y b) b:ℝ)/n := by
  let M := modulus Y b
  let P := M*M
  let k := n/P
  let u := numerator M b
  have hm := modpos Y b
  have cm := modcop Y b
  have pp : 0 < P := Nat.mul_pos hm hm
  have lt : k*P ≤ n := Nat.div_mul_le_self _ _
  have gt : n ≤ (k+1)*P := by rw [mul_comm]; exact (Nat.lt_mul_div_succ n pp).le
  have l : (k:ℝ)*u ≤ table M a b (b*n) := by
    exact_mod_cast ((table_dilate hm pb c cm k).ge.trans (table_mono M a b (Nat.mul_le_mul_left b lt)))
  have h : (table M a b (b*n):ℝ) ≤ ((k:ℝ)+1)*u := by
    exact_mod_cast ((table_mono M a b (Nat.mul_le_mul_left b gt)).trans (table_dilate hm pb c cm (k+1)).le)
  have x : (k:ℝ)*P ≤ n := by exact_mod_cast lt
  have z : (n:ℝ) ≤ ((k:ℝ)+1)*P := by exact_mod_cast gt
  have r := Nat.cast_nonneg (α:=ℝ) u
  have g : 0 < (P:ℝ) := by exact_mod_cast pp
  rw [proxy,approx,Real.dist_eq,abs_le]
  rw [← Nat.cast_mul]
  change -((u:ℝ)/n) ≤ (table M a b (b*n):ℝ)/(2*n) - (u:ℝ)/(2*P) ∧
    (table M a b (b*n):ℝ)/(2*n) - (u:ℝ)/(2*P) ≤ (u:ℝ)/n
  constructor <;> field_simp <;> linarith [mul_le_mul_of_nonneg_right l g.le,
    mul_le_mul_of_nonneg_right h g.le,mul_le_mul_of_nonneg_right x r,
    mul_le_mul_of_nonneg_right z r,mul_nonneg r g.le]

theorem rate_error {Y a b n : ℕ} {d : ℝ} (y : 0 < Y) (pa : 0 < a) (pb : 0 < b)
    (c : a.Coprime b) (hd : 0 < d) (p : 0 < n) :
    dist (rate ((a:ℝ)/b) d n) (approx Y b) ≤
      (b:ℝ)/Y + ((a:ℝ)+1+numerator (modulus Y b) b)/n := by
  refine (dist_triangle _ (proxy (modulus Y b) a b n) _).trans ?_
  exact (add_le_add (truncation y pa pb c hd p) (proxy_error pb c p Y)).trans_eq (by ring)

end
end First.Spectrum
