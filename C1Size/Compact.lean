import Scalars
namespace First.Compact
open Finset First.Shell

def credit (L : Sparse.Menu) (S : Targets) : ℚ :=
  (S.card:ℚ) - Sparse.go L S.card S

/-- Build one candidate dictionary for all prefixes of a finite set. -/
def value (S : Targets) : ℚ :=
  let L := Sparse.lines (S.sup id) S
  ∑ x ∈ S, (credit L (S.filter (· ≤ x)) - credit L (S.filter (· < x)))/(x:ℚ)

theorem value_eq {S : Targets} (p : ∀ x ∈ S, 0 < x) : value S = gain S := by
  have b : S ⊆ Icc 1 (S.sup id) :=
    fun x hx => mem_Icc.mpr ⟨p x hx,le_sup (f:=id) hx⟩
  have t {A : Targets} (s : A ⊆ S) : credit (Sparse.lines (S.sup id) S) A = save A := by
    rw [credit,Sparse.go_correct b s le_rfl]
    rfl
  unfold value gain
  dsimp only
  apply sum_congr rfl
  intro x _
  rw [t (filter_subset _ _),t (filter_subset _ _)]

/-- No enumeration over divisors of the factorial power or its squarefree kernel. -/
def runCompact (Y Z a j : ℕ) : ℚ :=
  alpha Z / 2 * ((sigmaM Z:ℚ) / modulus Z 1 -
    (value (joint Y Z a (j+1)) + weight Y Z (j+1)*value (small Y Z a)))

theorem run_correct (Y Z a j : ℕ) :
    runCompact Y Z a j = estimate Y Z a j := by
  have b (x) (hx : x ∈ small Y Z a) : 0 < x :=
    Nat.pos_of_dvd_of_pos (mem_small.mp hx).1 (modpos Z 1)
  have c (x) (hx : x ∈ joint Y Z a (j+1)) : 0 < x := by
    rw [← zero_slice] at hx
    exact Nat.pos_of_mem_divisors (slice_sub _ _ _ _ _ hx)
  rw [runCompact,value_eq b,value_eq c,weight_eq,two_costs]
  rw [alpha_eq,reciprocal_mod]

theorem equivalent (Y Z a j : ℕ) :
    runCompact Y Z a j = Shell.run Y Z a j := by rw [run_correct,run_eq]

theorem enclosure {Y Z : ℕ} (hy : 1 < Y) (yz : Y ≤ Z) (a j : ℕ) :
    |(runCompact Y Z a j:ℝ) - sInf Source.values| ≤ Real.log 4/(Z*Real.log Z) +
      (mass (between Y Z)^j*squares (between Y Z) + Y/2^a)/2 := by
  rw [run_correct,Source.all_values]
  exact estimate_error hy yz a j

def fast (Y k : ℕ) := runCompact Y (ceilingZ Y k) (cap Y k) (2*k)

theorem fast_bound {Y : ℕ} (hy : 4 ≤ Y) (k : ℕ) :
    |(fast Y k:ℝ) - sInf Source.values| ≤ constant k / (Y*(Real.log Y)^(k+1)) := by
  rw [fast,equivalent]
  exact computed_bound hy k

end First.Compact
