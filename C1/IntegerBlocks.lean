import ShiftCover

/-! Integer-valued k-term GPs, including rational ratios. -/
namespace IntegralGP
open Finset Filter Topology
noncomputable section

/-- Clear the last denominator in the ratio a/b written in lowest terms.
Allowing nonreduced parameters leaves the class of covers unchanged. -/
structure Block where
  d : ℕ
  a : ℕ
  b : ℕ
  deriving DecidableEq

def Valid (p : Block) := 0 < p.d ∧ 0 < p.b ∧ p.b < p.a
def term (p : Block) (k j : ℕ) := p.d * p.a^j * p.b^(k-1-j)
def Hits (p : Block) (k x : ℕ) := ∃ j < k, term p k j = x

def Covers (k n : ℕ) (S : Finset Block) :=
  (∀ p ∈ S, Valid p) ∧ ∀ x, 1 ≤ x → x ≤ n → ∃ p ∈ S, Hits p k x

def cost (k n : ℕ) : ℕ := sInf {r | ∃ S, Covers k n S ∧ S.card = r}
def rate (k n : ℕ) : ℝ := (cost k n:ℝ)/n

def multiples (n d : ℕ) : Finset ℕ := (Icc 1 (n/d)).image (d * ·)

theorem member {x n d : ℕ} (hx : 0 < x) (hn : x ≤ n) (hd : d ∣ x) :
    x ∈ multiples n d := by
  have h := Nat.pos_of_dvd_of_pos hd hx
  exact mem_image.mpr ⟨x/d,mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hx hd) h,
    Nat.div_le_div_right hn⟩,Nat.mul_div_cancel' hd⟩

theorem size (n d : ℕ) : (multiples n d).card ≤ n/d :=
  card_image_le.trans (by simp [Nat.card_Icc])

def bad (m n : ℕ) : Finset ℕ :=
  (Ico 1 n).biUnion (fun i => multiples n ((i+1)^(m+2)))

theorem exceptional {x d n : ℕ} (m : ℕ) (hx : 0 < x) (hn : x ≤ n)
    (hd : 2 ≤ d) (h : d^(m+2) ∣ x) : x ∈ bad m n := by
  have : d ≤ n := (Nat.le_self_pow (by omega : m+2 ≠ 0) d).trans ((Nat.le_of_dvd hx h).trans hn)
  refine mem_biUnion.mpr ⟨d-1,mem_Ico.mpr (by omega),?_⟩
  rw [Nat.sub_add_cancel (by omega : 1 ≤ d)]
  exact member hx hn h

theorem bad_bound (m n : ℕ) :
    ((bad m n).card:ℝ)*2^m ≤ n := by
  by_cases hn : n = 0
  · simp [bad,hn]
  have bound : (bad m n).card ≤ ∑ i ∈ Ico 1 n, n/((i+1)^(m+2)) :=
    card_biUnion_le.trans (sum_le_sum fun i _ => size n ((i+1)^(m+2)))
  have cast : ((bad m n).card:ℝ) ≤ ∑ i ∈ Ico 1 n, ((n/((i+1)^(m+2)):ℕ):ℝ) := by
    exact_mod_cast bound
  calc
    _ ≤ (∑ i ∈ Ico 1 n, ((n/((i+1)^(m+2)):ℕ):ℝ))*2^m :=
      mul_le_mul_of_nonneg_right cast (by positivity)
    _ ≤ ∑ i ∈ Ico 1 n, (-(n:ℝ)/(↑(i+1:ℕ)) - (-(n:ℝ)/i)) := by
      rw [sum_mul]
      apply sum_le_sum
      intro i hi
      have hi' := (mem_Ico.mp hi).1
      let t := n/((i+1)^(m+2))
      have u : (t:ℝ)*(i+1:ℝ)^(m+2) ≤ n := by exact_mod_cast Nat.div_mul_le_self n ((i+1)^(m+2))
      have one : (1:ℝ) ≤ i := by exact_mod_cast hi'
      have pos : (0:ℝ) < i := by exact_mod_cast hi'
      have a : (2:ℝ)^m ≤ (i+1:ℝ)^m := pow_le_pow_left₀ (by norm_num) (by linarith) _
      have b : (t:ℝ)*2^m*i*(i+1) ≤ n := by
        calc
          _ ≤ (t:ℝ)*(i+1)^m*(i+1)*(i+1) := by gcongr; linarith
          _ = (t:ℝ)*(i+1)^(m+2) := by ring
          _ ≤ _ := u
      rw [Nat.cast_add,Nat.cast_one]
      change (t:ℝ)*2^m ≤ _
      field_simp
      linarith
    _ ≤ n := by
      rw [sum_Ico_sub (fun j : ℕ => -(n:ℝ)/j) (by omega : 1 ≤ n)]
      have h : (0:ℝ) ≤ (n:ℝ)/n := by positivity
      simp only [Nat.cast_one,div_one,neg_div]
      linarith

end
end IntegralGP
