import RootSet
namespace First.Spectrum
open Finset
noncomputable section

variable {b L x y : ℕ}

def common (b x y : ℕ) := Nat.gcd (quad b x) (quad b y)
def remnant (b x y : ℕ) := quad b y / common b x y

theorem chosen (h : x ∈ selected b L) : b ≤ x ∧ x < 2*b ∧ x.Coprime b := by
  obtain ⟨a,c⟩ := mem_filter.mp (mem_sdiff.mp h).1
  exact ⟨(mem_Ico.mp a).1,(mem_Ico.mp a).2,c⟩

theorem quad_range (h : x ∈ selected b L) : b^2 ≤ quad b x ∧ quad b x ≤ 6*b^2 := by
  obtain ⟨a,c,_⟩ := chosen h
  exact ⟨by rw [sq]; exact Nat.mul_le_mul a (by omega : b ≤ x+b),
    (Nat.mul_le_mul c.le (show x+b ≤ 3*b by omega)).trans_eq (by ring)⟩

theorem qpos (s : Scale b L) (h : x ∈ selected b L) : 0 < quad b x :=
  (pow_pos s.pb _).trans_le (quad_range h).1

theorem gcpos (s : Scale b L) (h : x ∈ selected b L) (y : ℕ) : 0 < common b x y :=
  Nat.gcd_pos_of_pos_left _ (qpos s h)

theorem rem_mul (b x y : ℕ) : common b x y * remnant b x y = quad b y :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)

theorem overlap_small (s : Scale b L) (hx : x ∈ selected b L) (hy : y ∈ selected b L)
    (n : x ≠ y) : common b x y * L^4 ≤ b^2 := by
  classical
  by_contra! v
  let d := common b x y
  have pd : 0 < d := gcpos s hx y
  have a : d * (quad b x / d) = quad b x := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have c : d * (quad b y / d) = quad b y := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have f (z) (hz : z ∈ selected b L) (w : d*(quad b z/d) = quad b z) :
      quad b z / d ∈ Icc 1 (6*L^4) := by
    have pos : 0 < quad b z/d := Nat.pos_of_mul_pos_left (w.symm ▸ qpos s hz)
    refine mem_Icc.mpr ⟨pos,Nat.div_le_of_le_mul ((quad_range hz).2.trans ?_)⟩
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ v.le
  apply (mem_sdiff.mp hx).2
  refine mem_biUnion.mpr ⟨(quad b y / d,quad b x / d),mem_filter.mpr ⟨mem_product.mpr
    ⟨f y hy c,f x hx a⟩,?_⟩,?_⟩
  · intro e
    apply n
    apply (quad_strict b).injective
    exact a.symm.trans ((congrArg (d * ·) (Eq.symm e)).trans c)
  obtain ⟨l,r,_⟩ := chosen hy
  refine mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp hx).1).1,y,l,r,?_⟩
  change quad b y/d*quad b x = quad b x/d*quad b y
  exact mul_left_cancel₀ pd.ne' (by rw [← mul_assoc,c,← mul_assoc,a,mul_comm])

theorem rem_dvd {w v : ℕ} (s : Scale b L) (hx : x ∈ selected b L)
    (e : quad b x * w = quad b y * v) : remnant b x y ∣ w := by
  let d := common b x y
  have pd : 0 < d := gcpos s hx y
  have g : quad b x / d * w = quad b y / d * v := by
    apply mul_left_cancel₀ pd.ne'
    rw [← mul_assoc,← mul_assoc,Nat.mul_div_cancel' (show d ∣ quad b x from Nat.gcd_dvd_left _ _),
      Nat.mul_div_cancel' (show d ∣ quad b y from Nat.gcd_dvd_right _ _),e]
  exact (Nat.coprime_div_gcd_div_gcd (gcpos s hx y)).symm.dvd_of_dvd_mul_left
    (g.symm ▸ dvd_mul_right _ v)

end
end First.Spectrum
