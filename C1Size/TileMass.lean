import Multiplicative
namespace First.Tiles
open Finset First.Shell First.Compact
open scoped Classical

theorem full_mass {K : ℕ} (_hk : 0 < K) :
    prefixMass K (fun U => (U.card:ℚ)) = recip K.divisors := by
  apply sum_congr rfl
  intro s hs
  dsimp only
  rw [card_step hs]

theorem counted {K : ℕ} (hk : 0 < K) (n : ℕ) :
    (represented K n).card = ∑ t ∈ rough K n, (localSet K (n/t)).card := by
  have m : Set.MapsTo (part K) ↑(represented K n) ↑(rough K n) := by
    intro x hx
    obtain ⟨h,c⟩ := mem_filter.mp hx
    obtain ⟨p,b⟩ := mem_Icc.mp h
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨partpos K p,(First.part_le K x).trans b⟩,c⟩
  rw [card_eq_sum_card_fiberwise m]
  apply sum_congr rfl
  intro t ht
  change (fibre (part K) t (represented K n)).card = _
  have p : 0 < t := (mem_Icc.mp (mem_filter.mp ht).1).1
  rw [fibre_rep hk ht,card_image_of_injective _ (fun _ _ h => mul_left_cancel₀ p.ne' h)]

theorem density {K Y : ℕ} (hk : 0 < K) (e : K.primeFactors = Y.primesLE) :
    alpha Y * recip K.divisors = ((represented K (K*K)).card:ℚ) / ((K:ℚ)*K) := by
  have h := weighted hk (fun U => (U.card:ℚ)) (by simp)
  rw [full_mass hk,Nat.totient_eq_mul_prod_factors,e,← counted_cast] at h
  have p : (K:ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  unfold alpha
  field_simp at h ⊢
  linarith
where
  counted_cast : ((represented K (K*K)).card:ℚ) =
      ∑ t ∈ rough K (K*K), ((localSet K (K*K/t)).card:ℚ) := by
    rw [counted hk,Nat.cast_sum]

theorem density_le {K Y : ℕ} (hk : 0 < K) (e : K.primeFactors = Y.primesLE) :
    alpha Y * recip K.divisors ≤ 1 := by
  rw [density hk e,div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast (show (represented K (K*K)).card ≤ K*K from
    (card_filter_le _ _).trans (by simp [Nat.card_Icc]))

theorem density_near (Y : ℕ) :
    1 - (Y:ℚ)/4^Y ≤ alpha Y * recip (modulus Y 1).divisors := by
  let K := modulus Y 1
  have h : 0 < K := modpos Y 1
  have r : (represented K (K*K)).card + (smallLoss Y 1 (K*K)).card = K*K :=
    (card_filter_add_card_filter_not (s:=Icc 1 (K*K)) (regular K)).trans (by simp [Nat.card_Icc])
  have t : (represented K (K*K)).card*4^Y + Y*(K*K) ≥ K*K*4^Y := by
    have l := cap_bound Y 1 (K*K)
    rw [pow_mul,show (2:ℕ)^2=4 by decide] at l
    exact (Nat.add_le_add_left l _).trans' (by rw [← add_mul,r])
  have u : ((represented K (K*K)).card:ℚ)*4^Y + Y*((K:ℚ)*K) ≥ (K:ℚ)*K*4^Y :=
    by exact_mod_cast t
  rw [density h (modfac Y)]
  field_simp
  linarith

end First.Tiles
