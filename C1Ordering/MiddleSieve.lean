import SquareSieve
namespace First.Spectrum
open Finset Filter
noncomputable section

variable {b L x y : ℕ}

def tangled (a b L x n : ℕ) := (others b L x).biUnion fun y => hits a b n (remnant b x y)

theorem quad_co (hy : y ∈ selected b L) : (quad b y).Coprime b := by
  have c := (chosen hy).2.2
  exact c.mul_left (by simpa using c)

theorem hit_weight (hy : y ∈ selected b L) (a x n : ℕ) :
    b^2*(hits a b n (remnant b x y)).card ≤ n * common b x y + b^2 := by
  let r := remnant b x y
  have g : r.Coprime b := (quad_co hy).of_dvd_left (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _))
  refine (Nat.mul_le_mul_left _ (hits_bound g a n)).trans ?_
  rw [Nat.mul_add,mul_one]
  apply Nat.add_le_add_right
  calc
    _ ≤ quad b y*(n/r) := Nat.mul_le_mul_right _ (quad_range hy).1
    _ = (n/r*r)*common b x y := by
      rw [mul_comm _ (common b x y),mul_comm (n/r),← mul_assoc,show common b x y*r = _ from rem_mul b x y]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.div_mul_le_self n r)

theorem low_tangle (s : Scale b L) (hx : x ∈ selected b L) (a : ℕ) :
    ∀ᶠ n in atTop, 16*(tangled a b L x n).card ≤ n := by
  let T := others b L x
  filter_upwards [eventually_ge_atTop (64*T.card)] with n hn
  have u : b^2*(tangled a b L x n).card ≤ n*(∑ y ∈ T, common b x y) + T.card*b^2 := by
    refine (Nat.mul_le_mul_left _ card_biUnion_le).trans ?_
    rw [Finset.mul_sum]
    refine (sum_le_sum fun y hy => hit_weight (mem_of_mem_erase hy) a x n).trans ?_
    rw [sum_add_distrib,← Finset.mul_sum,sum_const,smul_eq_mul]
    exact le_rfl
  have e := Nat.mul_le_mul_left n (gcd_sum s hx)
  change n * (64 * (∑ y ∈ T, common b x y)) ≤ _ at e
  apply Nat.le_of_mul_le_mul_left _ (pow_pos s.pb 2)
  nlinarith only [e, Nat.mul_le_mul_right (b^2) hn, u, Nat.zero_le (b^2*n)]

def eligible (a b L x n : ℕ) :=
  range n \ (nonsq a b n ∪ tangled a b L x n)

theorem eligible_count (s : Scale b L) (hx : x ∈ selected b L) {a : ℕ} (pa : 0 < a) :
    ∀ᶠ n in atTop, n ≤ 8*(eligible a b L x n).card := by
  filter_upwards [nonsq_count pa b,low_tangle s hx a] with n g h
  have u := le_card_sdiff (nonsq a b n ∪ tangled a b L x n) (range n)
  rw [card_range] at u
  have := card_union_le (nonsq a b n) (tangled a b L x n)
  unfold eligible
  omega

end
end First.Spectrum
