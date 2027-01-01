import GcdSum
namespace First.Spectrum
open Finset Filter Topology
noncomputable section
open scoped Classical

def clean (b w : ℕ) := ∀ d > 1, Nat.Coprime d b → ¬d^2 ∣ w
def nonsq (a b n : ℕ) := (range n).filter fun i => ¬clean b (a+b*i)
def starts (b m : ℕ) := (Ioc 1 m).filter fun d => d.Coprime b
def weight (b m : ℕ) := ∑ d ∈ starts b m, (1:ℝ)/(d:ℝ)^2

theorem square_count {a b : ℕ} (p : 0 < a) (n : ℕ) :
    ((nonsq a b n).card:ℝ) ≤ n*weight b (a+b*n).sqrt + (a+b*n).sqrt := by
  let M := (a+b*n).sqrt
  let D := starts b M
  have s : nonsq a b n ⊆ D.biUnion (fun d => hits a b n (d^2)) := by
    intro i hi
    obtain ⟨r,w⟩ := mem_filter.mp hi
    unfold clean at w
    push Not at w
    obtain ⟨d,g,c,v⟩ := w
    have l := (Nat.le_of_dvd (show 0 < a+b*i by omega) v).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (mem_range.mp r).le) _)
    rw [sq] at l
    exact mem_biUnion.mpr ⟨d,mem_filter.mpr ⟨mem_Ioc.mpr ⟨g,Nat.le_sqrt.mpr l⟩,c⟩,
      mem_filter.mpr ⟨r,v⟩⟩
  have f (d) (hd : d ∈ D) : ((hits a b n (d^2)).card:ℝ) ≤ (n:ℝ)*(1/(d:ℝ)^2)+1 := by
    obtain ⟨m,c⟩ := mem_filter.mp hd
    have q := Nat.zero_lt_of_lt (mem_Ioc.mp m).1
    have u := hits_bound (c.pow_left 2) a n
    have t : (↑(n/d^2):ℝ)*(d:ℝ)^2 ≤ n := by exact_mod_cast Nat.div_mul_le_self n (d^2)
    apply (show ((hits a b n (d^2)).card:ℝ) ≤ ↑(n/d^2:ℕ) + (1:ℝ) by exact_mod_cast u).trans
    rw [← mul_div_assoc,mul_one]
    exact add_le_add (le_div_iff₀ (by positivity) |>.mpr t) le_rfl
  have v : D.card ≤ M := (card_filter_le _ _).trans (by simp [Nat.card_Ioc,M])
  have u := (card_le_card s).trans card_biUnion_le
  refine (Nat.cast_le.mpr u).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum f).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one]
  exact add_le_add le_rfl (Nat.cast_le.mpr v)

theorem weight_bound (b m : ℕ) : weight b m ≤ 3/4 := by
  have u : starts b m ⊆ insert 2 (Ioc 2 m) := by
    intro i hi
    have := mem_Ioc.mp (mem_filter.mp hi).1
    rw [mem_insert,mem_Ioc]
    omega
  unfold weight
  refine (sum_le_sum_of_subset_of_nonneg u (fun _ _ _ => by positivity)).trans ?_
  rw [sum_insert (by simp)]
  refine (add_le_add le_rfl (telescope (by decide : 0<2) m)).trans ?_
  norm_num

theorem nonsq_count {a : ℕ} (pa : 0 < a) (b : ℕ) :
    ∀ᶠ n in atTop, 16*(nonsq a b n).card ≤ 13*n := by
  filter_upwards [(sqrt_cost a b).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/16)),
    eventually_gt_atTop (0:ℕ)] with n g hn
  have l := (div_lt_iff₀ (by positivity : (0:ℝ)<n)).mp g
  have t := mul_le_mul_of_nonneg_left (weight_bound b (a+b*n).sqrt) (Nat.cast_nonneg (α:=ℝ) n)
  have u : (16:ℝ)*(nonsq a b n).card ≤ 13*n := by linarith [square_count (b:=b) pa n]
  exact_mod_cast u

theorem clean_factor {b x y u v : ℕ} (px : 0 < x) 
    (cx : x.Coprime b) (cv : clean b v) (e : x^2*u = y^2*v) : x ∣ y := by
  let d := x.gcd y
  have pd : 0 < d := Nat.gcd_pos_of_pos_left _ px
  have dx : d ∣ x := Nat.gcd_dvd_left _ _
  have dy : d ∣ y := Nat.gcd_dvd_right _ _
  have r : (x/d)^2*u = (y/d)^2*v := by
    apply mul_left_cancel₀ (by positivity : d^2 ≠ 0)
    rw [← mul_assoc,← mul_assoc,← mul_pow,← mul_pow,Nat.mul_div_cancel' dx,Nat.mul_div_cancel' dy,e]
  have a : (x/d)^2 ∣ v := (((Nat.coprime_div_gcd_div_gcd pd).pow_left 2).pow_right 2).dvd_of_dvd_mul_left
    (show (x/d)^2 ∣ (y/d)^2*v from ⟨u,r.symm⟩)
  have p : 0 < x/d := Nat.div_pos (Nat.le_of_dvd px dx) pd
  have t : x/d ≤ 1 := le_of_not_gt fun l => cv _ l (cx.of_dvd_left (Nat.div_dvd_of_dvd dx)) a
  have f := Nat.mul_div_cancel' dx
  rw [show x/d = 1 by omega,mul_one] at f
  exact f ▸ dy

end
end First.Spectrum
