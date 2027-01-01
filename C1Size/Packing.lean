import TilePrice
namespace First.Tiles
open Finset First.Shell First.Compact

theorem smooth_prod {S : Targets} {Y : ℕ} (s : Smooth S Y) {p : ℕ} (pr : p.Prime)
    (d : p ∣ ∏ i ∈ S,i) : p ≤ Y := by
  induction S using Finset.induction_on with
  | empty =>
    rw [prod_empty] at d
    exact (pr.not_dvd_one d).elim
  | @insert i T n ih =>
    rw [prod_insert n] at d
    rcases pr.dvd_mul.mp d with u|v
    · exact s i (mem_insert_self _ _) p pr u
    exact ih (fun x hx => s x (mem_insert_of_mem hx)) v

theorem larger {S : Targets} {Y : ℕ} (t : Tile S) (s : Smooth S Y) :
    ∃ K : ℕ, 0 < K ∧ K.primeFactors = Y.primesLE ∧
      (modulus Y 1 ∣ K) ∧ ∀ x ∈ S, ∀ r ∈ (modulus Y 1).divisors, r*x ∣ K := by
  let M := modulus Y 1
  let L := ∏ i ∈ S,i
  have p : 0 < M*L := Nat.mul_pos (modpos Y 1) (prod_pos t.1)
  refine ⟨M*L,p,?_,dvd_mul_right _ _,fun x hx r hr => Nat.mul_dvd_mul
    (Nat.mem_divisors.mp hr).1 (dvd_prod_of_mem (fun i => i) hx)⟩
  ext q
  rw [Nat.mem_primeFactors,Nat.mem_primesLE]
  constructor
  · rintro ⟨pr,d,_⟩
    refine ⟨?_,pr⟩
    rcases pr.dvd_mul.mp d with u|v
    · exact prime_small pr u
    exact smooth_prod s pr v
  rintro ⟨l,pr⟩
  exact ⟨pr,dvd_mul_of_dvd_left (prime_mod (pr.pos.trans_le l) pr l (Nat.coprime_one_right _)) _,p.ne'⟩

theorem pack_weight {K : ℕ} (hk : 0 < K) {T S : Targets}
    (d : ∀ t ∈ T, ∀ s ∈ S, t*s ∣ K)
    (inj : ∀ t ∈ T, ∀ s ∈ S, ∀ u ∈ T, ∀ b ∈ S, t*s = u*b → t = u ∧ s = b) :
    recip T * recip S ≤ recip K.divisors := by
  let f := fun z : ℕ × ℕ => z.1*z.2
  have m : (T ×ˢ S).image f ⊆ K.divisors := by
    intro x hx
    obtain ⟨⟨r,a⟩,h,rfl⟩ := mem_image.mp hx
    obtain ⟨u,v⟩ := mem_product.mp h
    exact Nat.mem_divisors.mpr ⟨d r u a v,hk.ne'⟩
  have i : Set.InjOn f ↑(T ×ˢ S) := by
    rintro ⟨r,a⟩ h ⟨u,b⟩ k e
    obtain ⟨hr,ha⟩ := mem_product.mp h
    obtain ⟨hu,hb⟩ := mem_product.mp k
    obtain ⟨er,ea⟩ := inj r hr a ha u hu b hb e
    exact Prod.ext er ea
  have e : recip T * recip S = recip ((T ×ˢ S).image f) := by
    rw [recip,recip,recip,sum_image i,sum_product,sum_mul]
    apply sum_congr rfl
    intro r _
    rw [mul_sum]
    apply sum_congr rfl
    intro a _
    simp [f,mul_comm]
  rw [e]
  exact sum_le_sum_of_subset_of_nonneg m (fun _ _ _ => by positivity)

end First.Tiles
