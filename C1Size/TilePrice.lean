import TileMass
namespace First.Tiles
open Finset First.Shell First.Compact
noncomputable section

def mass (S : Targets) : ℚ := ∑ s ∈ S, ((F (S.filter (· ≤ s)):ℚ) - F (S.filter (· < s)))/s

def price (S : Targets) : ℚ := mass S / (2 * recip S)

theorem prefix_sub {K : ℕ} {S : Targets} (d : S ⊆ K.divisors) :
    mass S = prefixMass K (fun U => (F (S ∩ U):ℚ)) := by
  have lower (s) (hs : s ∈ K.divisors) : S ∩ localSet K (s-1) = S.filter (· < s) := by
    ext x
    simp only [mem_inter,localSet,mem_filter,mem_Icc]
    by_cases m : x ∈ S
    · have u := d m
      have p := Nat.pos_of_mem_divisors u
      have q := Nat.pos_of_mem_divisors hs
      simp only [m,(Nat.mem_divisors.mp u).1,true_and,and_true]
      omega
    simp [m]
  have upper (s) : S ∩ localSet K s = S.filter (· ≤ s) := by
    ext x
    simp only [mem_inter,localSet,mem_filter,mem_Icc]
    by_cases m : x ∈ S
    · have u := d m
      simp [m,show 1 ≤ x from Nat.pos_of_mem_divisors u,(Nat.mem_divisors.mp u).1]
    simp [m]
  have t : prefixMass K (fun U => (F (S ∩ U):ℚ)) =
      ∑ s ∈ K.divisors, ((F (S.filter (· ≤ s)):ℚ) - F (S.filter (· < s)))/s :=
    sum_congr rfl fun s hs => by dsimp only; rw [lower s hs,upper]
  rw [t,mass]
  apply sum_subset d
  intro s _ ns
  have e : S.filter (· ≤ s) = S.filter (· < s) := by
    apply filter_congr
    intro x m
    have : x ≠ s := by rintro rfl; contradiction
    omega
  simp [e]

theorem full_price {K : ℕ} (hk : 0 < K) :
    mass K.divisors = prefixMass K (fun U => (F U:ℚ)) := by
  rw [prefix_sub (Subset.rfl : K.divisors ⊆ K.divisors)]
  apply sum_congr rfl
  intro x _
  have e (n : ℕ) : K.divisors ∩ localSet K n = localSet K n :=
    inter_eq_right.mpr fun _ hx => Nat.mem_divisors.mpr ⟨(mem_filter.mp hx).2,hk.ne'⟩
  dsimp only
  rw [e,e]

theorem scale_mass {r : ℕ} (p : 0 < r) (S : Targets) : mass (S.image (r*·)) = mass S / r := by
  have inj : Function.Injective (r*·) := fun _ _ h => mul_left_cancel₀ p.ne' h
  rw [mass,mass,sum_image inj.injOn,sum_div]
  apply sum_congr rfl
  intro x _
  have l : ((S.image (r*·)).filter (· ≤ r*x)) = (S.filter (· ≤ x)).image (r*·) := by
    simp [filter_image,Nat.mul_le_mul_left_iff p]
  have t : ((S.image (r*·)).filter (· < r*x)) = (S.filter (· < x)).image (r*·) := by
    simp [filter_image,Nat.mul_lt_mul_left p]
  rw [l,t,scale _ _ p,scale _ _ p,Nat.cast_mul,div_div,mul_comm (r:ℚ)]

theorem mass_nonneg (S : Targets) : 0 ≤ mass S := by
  apply sum_nonneg
  intro x _
  exact div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (mono (fun _ h => mem_filter.mpr
    ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.le⟩)))) (Nat.cast_nonneg _)

theorem recip_pos {S : Targets} (t : Tile S) : 0 < recip S :=
  sum_pos (fun x hx => by have := t.1 x hx; positivity) ⟨1,t.2.1⟩

theorem divisor_price_le {K : ℕ} (hk : 0 < K) : price K.divisors ≤ 1/2 := by
  have p := recip_pos (divisor_tile hk)
  have b : mass K.divisors ≤ recip K.divisors := by
    rw [full_price hk,← full_mass hk]
    exact prefix_order hk (by simp) fun t => Nat.cast_le.mpr (trivialF _)
  unfold price
  field_simp
  exact b

theorem cost_cover {K : ℕ} (hk : 0 < K) (T : Targets) (B : ℕ → Targets) {S : Targets}
    (s : S ⊆ K.divisors) (b : ∀ i ∈ T, B i ⊆ K.divisors) (c : S ⊆ T.biUnion B) :
    mass S ≤ ∑ i ∈ T, mass (B i) := by
  let V := fun U : Targets => ∑ i ∈ T, (F (B i ∩ U):ℚ)
  have h : prefixMass K V = ∑ i ∈ T, mass (B i) := by
    rw [sum_congr rfl (fun i hi => prefix_sub (b i hi))]
    simp only [prefixMass,V,← sum_sub_distrib, sum_div]
    rw [sum_comm]
  rw [← h,prefix_sub s]
  apply prefix_order hk (by simp [V])
  intro t
  dsimp only [V]
  rw [← Nat.cast_sum]
  apply Nat.cast_le.mpr
  refine le_trans ?_ (multi T (fun i => B i ∩ localSet K t))
  apply mono
  intro x hx
  obtain ⟨u,v⟩ := mem_inter.mp hx
  obtain ⟨i,hi,m⟩ := mem_biUnion.mp (c u)
  exact mem_biUnion.mpr ⟨i,hi,mem_inter.mpr ⟨m,v⟩⟩

end
end First.Tiles
