import Blocks
namespace First.Tiles
open Finset First.Compact
noncomputable section
open scoped Classical

def labels (Z : ℕ) (R : Set ℕ) := (modulus Z 1).divisors.filter (· ∈ R)

theorem positive_labels (Z : ℕ) (R : Set ℕ) : Pos (labels Z R) :=
  fun _ h => Nat.pos_of_mem_divisors (mem_filter.mp h).1

theorem ledger {S : Targets} {Z : ℕ} {R : Set ℕ} (t : Tile S) (s : Smooth S Z)
    (c : Complement S R) :
    alpha Z * recip S * benefit S (labels Z R) ≤ price S - approxC Z := by
  obtain ⟨K,pk,e,d,u⟩ := larger t s
  let M := modulus Z 1
  let T := labels Z R
  have sub : M.divisors ⊆ K.divisors :=
    fun _ hx => Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hx).1.trans d,pk.ne'⟩
  have cover : M.divisors ⊆ blocks T S := by
    intro x hx
    obtain ⟨r,hr,b,hb,rfl⟩ := c.1 x (Nat.pos_of_mem_divisors hx)
    have dv := (dvd_mul_right r b).trans (Nat.mem_divisors.mp hx).1
    exact blocks_mem.mpr ⟨r,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dv,(modpos Z 1).ne'⟩,hr⟩,
      b,hb,rfl⟩
  have bound : blocks T S ⊆ K.divisors := by
    intro x hx
    obtain ⟨r,hr,b,hb,rfl⟩ := blocks_mem.mp hx
    exact Nat.mem_divisors.mpr ⟨u b hb r (mem_filter.mp hr).1,pk.ne'⟩
  have cost : mass M.divisors ≤ mass (blocks T S) := by
    rw [prefix_sub sub,prefix_sub bound]
    apply prefix_order pk (by simp)
    exact fun i => Nat.cast_le.mpr (mono (inter_subset_inter cover Subset.rfl))
  have w : recip T * recip S ≤ recip K.divisors :=
    pack_weight pk (fun r hr b hb => u b hb r (mem_filter.mp hr).1)
      (fun r hr b hb q hq a ha => c.2 r (mem_filter.mp hr).2 b hb q (mem_filter.mp hq).2 a ha)
  have p := alpha_pos Z
  have wt := (mul_le_mul_of_nonneg_left w p.le).trans (density_le pk e)
  have q := recip_pos t
  have f : 0 ≤ price S := by linarith [price_lower t]
  rw [approx_mass,benefit]
  change alpha Z * recip S * (recip T*price S - mass (blocks T S)/(2*recip S)) ≤
    price S - alpha Z/2 * mass M.divisors
  have eq : alpha Z * recip S * (mass (blocks T S)/(2*recip S)) =
      alpha Z/2 * mass (blocks T S) := by field_simp
  rw [mul_sub,eq]
  linarith [mul_le_mul_of_nonneg_right wt f,mul_le_mul_of_nonneg_left cost p.le]

def baseSet (S : Targets) (Y Z : ℕ) :=
  clean (clean (modulus Z 1).divisors (atoms S)) (Pairs.band Y)

theorem base_weight {S : Targets} (t : Tile S) {Y Z : ℕ} (y : 0 < Y) (z : 2 ≤ Z) :
    1/16 ≤ alpha Z * recip S * recip (baseSet S Y Z) := by
  let M := modulus Z 1
  let W := clean M.divisors (atoms S)
  have d : Down M.divisors := fun _ h _ dv =>
    Nat.mem_divisors.mpr ⟨dv.trans (Nat.mem_divisors.mp h).1,(modpos Z 1).ne'⟩
  have r := clean_many d (B:=atoms S) (fun _ h => t.1 _ (atom_mem h))
  have b := clean_many (clean_down d (atoms S)) (B:=Pairs.band Y)
    (fun _ h => (Pairs.data h).2.2.1.pos)
  have u : (Z:ℚ)^3 ≤ 4^Z := by exact_mod_cast cube_bound z
  have g : (2:ℚ) ≤ Z := by exact_mod_cast z
  have l : (Z:ℚ)/4^Z ≤ 1/2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_left (show (2:ℚ) ≤ (Z:ℚ)^2 by nlinarith) (Nat.cast_nonneg Z)]
  have j : 1/2 ≤ alpha Z * recip M.divisors :=
    le_trans (by linarith : (1:ℚ)/2 ≤ 1 - (Z:ℚ)/4^Z) (density_near Z)
  have a := atoms_density t
  have h : 1/4 ≤ alpha Z * recip S * recip W := by
    have v := mul_le_mul a j (by norm_num) (by linarith)
    have p := recip_pos t
    have q := alpha_pos Z
    change rho (atoms S) * recip M.divisors ≤ recip W at r
    linarith [mul_le_mul_of_nonneg_left r (show 0 ≤ alpha Z * recip S by positivity)]
  have q := alpha_pos Z
  have p := recip_pos t
  change rho (Pairs.band Y)*recip W ≤ recip (baseSet S Y Z) at b
  have v := mul_le_mul (band_weight y) h (by norm_num) (by linarith [band_weight y])
  linarith [mul_le_mul_of_nonneg_left b (show 0 ≤ alpha Z * recip S by positivity)]

end
end First.Tiles

