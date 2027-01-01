import TileProduct
namespace First.Tiles
open Finset First.Compact
noncomputable section

theorem blocks_recip {S D : Targets} (u : ∀ d ∈ D, 0 < d)
    (co : ∀ d ∈ D, ∀ s ∈ S, d.Coprime s) :
    recip (blocks D S) = recip D * recip S := by
  let f := fun z : ℕ × ℕ => z.1*z.2
  have i : Set.InjOn f ↑(D ×ˢ S) := by
    rintro ⟨r,a⟩ h ⟨v,b⟩ k e
    obtain ⟨hr,ha⟩ := mem_product.mp h
    obtain ⟨hv,hb⟩ := mem_product.mp k
    change r*a = v*b at e
    have z : r ∣ v := (co _ hr _ hb).dvd_of_dvd_mul_right (by rw [← e]; exact dvd_mul_right _ _)
    have w : v ∣ r := (co _ hv _ ha).dvd_of_dvd_mul_right (by rw [e]; exact dvd_mul_right _ _)
    have eq := Nat.dvd_antisymm z w
    subst v
    exact Prod.ext rfl (mul_left_cancel₀ (u _ hr).ne' e)
  rw [blocks,recip,recip,recip,sum_image i,sum_product,sum_mul]
  apply sum_congr rfl
  intro r _
  rw [mul_sum]
  apply sum_congr rfl
  intro a _
  simp [f,mul_comm]

theorem mass_packets {D S : Targets} (t : ∀ s ∈ S, 0 < s) (u : ∀ d ∈ D, 0 < d)
    {A : Targets}
    {b : ℕ} (hb : b ∈ D) (m : ∀ d ∈ A, b ≤ d)
    (plan : ∀ x ∈ S, F (A.image (· * x)) ≤ 2) :
    mass (blocks D S) ≤ recip (D \ A)*mass S + 2 * (recip S / b) := by
  let B := blocks D S
  let K := ∏ i ∈ B, i
  have pk : 0 < K := by
    apply prod_pos
    intro x hx
    obtain ⟨⟨d,s⟩,h,rfl⟩ := mem_image.mp hx
    exact Nat.mul_pos (u d (mem_product.mp h).1) (t s (mem_product.mp h).2)
  have bd : B ⊆ K.divisors :=
    fun _ hx => Nat.mem_divisors.mpr ⟨dvd_prod_of_mem (fun i => i) hx,pk.ne'⟩
  let C := fun d => S.image (d*·)
  have cd (d) (hd : d ∈ D) : C d ⊆ K.divisors := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact bd (mem_image.mpr ⟨(d,x),mem_product.mpr ⟨hd,hx⟩,rfl⟩)
  let V := fun U : Targets => ∑ d ∈ D \ A, (F (C d ∩ U):ℚ)
  let W := fun U : Targets => ((C b ∩ U).card:ℚ)
  have vp : prefixMass K V = recip (D \ A)*mass S := by
    have aux : prefixMass K V = ∑ d ∈ D \ A, mass (C d) := by
      rw [sum_congr rfl (fun i hi => prefix_sub (cd i (mem_sdiff.mp hi).1))]
      simp only [prefixMass,V,← sum_sub_distrib,sum_div]
      rw [sum_comm]
    rw [aux,recip,sum_mul]
    apply sum_congr rfl
    intro d hd
    dsimp only [C]
    rw [scale_mass (u _ (mem_sdiff.mp hd).1),one_div,div_eq_mul_inv,mul_comm]
  have wp : prefixMass K W = recip S / b := by
    have eq : prefixMass K W = recip (C b) := by
      have g := gain_sum (cd b hb)
      have z := prefix_sub (cd b hb)
      have r : gain (C b) + mass (C b) = recip (C b) := by
        rw [gain,mass,recip,← sum_add_distrib]
        apply sum_congr rfl
        intro x hx
        have k : (C b).filter (· ≤ x) = insert x ((C b).filter (· < x)) := by
          ext i
          by_cases e : i = x <;> simp [e,hx]
          omega
        have n : x ∉ (C b).filter (· < x) := by simp
        rw [← add_div,save,save,k,card_insert_of_notMem n,Nat.cast_add,Nat.cast_one]
        ring
      rw [← r,g,z,prefixMass,prefixMass,prefixMass,← sum_add_distrib]
      apply sum_congr rfl
      intro x _
      dsimp only [save,W]
      ring
    have inj : Function.Injective (b*·) := fun _ _ h => mul_left_cancel₀ (u _ hb).ne' h
    rw [eq,recip,recip,sum_image inj.injOn,sum_div]
    apply sum_congr rfl
    intro x _
    rw [Nat.cast_mul,div_div,mul_comm (b:ℚ)]
  have join : prefixMass K (fun U => V U + 2*W U) = prefixMass K V + 2*prefixMass K W := by
    rw [prefixMass,prefixMass,prefixMass,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    ring
  rw [← vp,← wp,← join,prefix_sub bd]
  apply prefix_order pk (by simp [V,W])
  intro n
  let U := localSet K n
  let X := S.filter (fun x => b*x ∈ U)
  have xsz : X.card = (C b ∩ U).card := by
    have e : C b ∩ U = X.image (b*·) := by
      ext y
      constructor
      · intro h
        obtain ⟨p,q⟩ := mem_inter.mp h
        obtain ⟨x,hx,rfl⟩ := mem_image.mp p
        exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,q⟩,rfl⟩
      intro h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact mem_inter.mpr ⟨mem_image_of_mem _ (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
    rw [e,card_image_of_injective _ (fun _ _ h => mul_left_cancel₀ (u _ hb).ne' h)]
  let J := (D \ A).biUnion fun d => C d ∩ U
  let I := X.biUnion fun x => A.image (·*x)
  have w : B ∩ U ⊆ J ∪ I := by
    intro y hy
    obtain ⟨p,q⟩ := mem_inter.mp hy
    obtain ⟨⟨d,x⟩,h,rfl⟩ := mem_image.mp p
    obtain ⟨hd,hx⟩ := mem_product.mp h
    change d*x ∈ U at q
    by_cases v : d ∈ A
    · have dv := (Nat.mem_divisors.mp (cd b hb (mem_image_of_mem _ hx))).1
      have z : b*x ∈ U := mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos (u _ hb) (t x hx),
        (Nat.mul_le_mul_right x (m d v)).trans (mem_Icc.mp (mem_filter.mp q).1).2⟩,dv⟩
      exact mem_union_right _ (mem_biUnion.mpr ⟨x,mem_filter.mpr ⟨hx,z⟩,mem_image_of_mem _ v⟩)
    exact mem_union_left _ (mem_biUnion.mpr ⟨d,mem_sdiff.mpr ⟨hd,v⟩,
      mem_inter.mpr ⟨mem_image_of_mem _ hx,q⟩⟩)
  have i : F I ≤ 2*(C b ∩ U).card := by
    apply (multi _ _).trans
    apply (sum_le_sum (fun x hx => plan x (mem_filter.mp hx).1)).trans
    rw [← xsz]
    simp [X,mul_comm]
  have z := (mono w).trans ((sub J I).trans (Nat.add_le_add (multi _ _) i))
  dsimp only [V,W]
  rw [← Nat.cast_sum]
  exact_mod_cast z

end
end First.Tiles
