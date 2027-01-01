import Packing
namespace First.Tiles
open Finset First.Shell First.Compact Filter Topology
noncomputable section

theorem approx_mass (Y : ℕ) :
    approxC Y = alpha Y / 2 * mass (modulus Y 1).divisors := by
  rw [compressed,prefix_exact,alpha_eq,full_price (modpos Y 1)]

theorem alpha_pos (Y : ℕ) : 0 < alpha Y := by
  have h := Nat.totient_pos.mpr (modpos Y 1)
  have b : (0:ℚ) < ((modulus Y 1).totient:ℚ)/(2*modulus Y 1) := by
    have := modpos Y 1
    positivity
  rw [alpha_eq] at b
  linarith

theorem dominates {S : Targets} {Y : ℕ} (t : Tile S) (s : Smooth S Y) :
    approxC Y ≤ price S := by
  classical
  obtain ⟨K,pk,e,d,u⟩ := larger t s
  obtain ⟨R,rep,inj⟩ := t.2.2
  let M := modulus Y 1
  let T := M.divisors.filter (· ∈ R)
  have sub : M.divisors ⊆ K.divisors :=
    fun _ hx => Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hx).1.trans d,pk.ne'⟩
  have cover : M.divisors ⊆ T.biUnion (fun r => S.image (r*·)) := by
    intro x hx
    obtain ⟨r,hr,b,hb,rfl⟩ := rep x (Nat.pos_of_mem_divisors hx)
    have dv := (dvd_mul_right r b).trans (Nat.mem_divisors.mp hx).1
    exact mem_biUnion.mpr ⟨r,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dv,(modpos Y 1).ne'⟩,hr⟩,
      mem_image.mpr ⟨b,hb,rfl⟩⟩
  have bound (r) (hr : r ∈ T) : S.image (r*·) ⊆ K.divisors := by
    intro x hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
    exact Nat.mem_divisors.mpr ⟨u b hb r (mem_filter.mp hr).1,pk.ne'⟩
  have mass_le : mass M.divisors ≤ mass S * recip T := by
    refine (cost_cover pk T _ sub bound cover).trans_eq ?_
    rw [recip,mul_sum]
    apply sum_congr rfl
    intro r hr
    rw [scale_mass (Nat.pos_of_mem_divisors (mem_filter.mp hr).1),← mul_div_assoc,mul_one]
  have w : recip T * recip S ≤ recip K.divisors :=
    pack_weight pk (fun r hr b hb => u b hb r (mem_filter.mp hr).1)
      (fun r hr b hb q hq a ha => inj r (mem_filter.mp hr).2 b hb q (mem_filter.mp hq).2 a ha)
  have p := alpha_pos Y
  have wt := (mul_le_mul_of_nonneg_left w p.le).trans (density_le pk e)
  have q := recip_pos t
  rw [approx_mass,price,le_div_iff₀ (by positivity)]
  change alpha Y/2 * mass M.divisors * (2*recip S) ≤ mass S
  calc
    _ ≤ alpha Y/2 * (mass S * recip T) * (2*recip S) := by gcongr
    _ = mass S * (alpha Y*(recip T*recip S)) := by ring
    _ ≤ mass S := mul_le_of_le_one_right (mass_nonneg S) wt

theorem strict {S : Targets} (t : Tile S) : sInf Source.values < (price S:ℝ) := by
  obtain ⟨Y,e,h⟩ := (sharp_source.1.and (eventually_ge_atTop (S.sup id))).exists
  have s : Smooth S Y := by
    intro x hx p _ d
    exact (Nat.le_of_dvd (t.1 _ hx) d).trans ((le_sup (f:=id) hx).trans h)
  exact e.trans_le (by exact_mod_cast dominates t s)

theorem uniform_gap : ∀ᶠ Y : ℕ in atTop, ∀ S : Targets, Tile S → Smooth S Y →
    1/(51200*(Y:ℝ)*Real.log Y) ≤ (price S:ℝ) - sInf Source.values := by
  filter_upwards [signed_rate] with Y h S t s
  have l : (approxC Y:ℝ) ≤ (price S:ℝ) := by exact_mod_cast dominates t s
  rw [Source.all_values]
  exact h.1.trans (sub_le_sub l le_rfl)

end
end First.Tiles
