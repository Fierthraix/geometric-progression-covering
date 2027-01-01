import Harmonic
namespace First.Tiles
open Finset First.Compact
noncomputable section

def Pos (S : Targets) := ∀ x ∈ S, 0 < x

theorem blocks_mem {A B : Targets} {x : ℕ} :
    x ∈ blocks A B ↔ ∃ a ∈ A, ∃ b ∈ B, a*b = x := by
  simp [blocks]
  grind

theorem blocks_pos {A B : Targets} (p : Pos A) (q : Pos B) : Pos (blocks A B) := by
  intro x hx
  obtain ⟨a,ha,b,hb,rfl⟩ := blocks_mem.mp hx
  exact Nat.mul_pos (p a ha) (q b hb)

theorem blocks_exchange (A B S : Targets) :
    blocks (blocks A B) S = blocks B (blocks A S) := by
  ext x
  constructor
  · intro h
    obtain ⟨z,hz,s,hs,rfl⟩ := blocks_mem.mp h
    obtain ⟨a,ha,b,hb,rfl⟩ := blocks_mem.mp hz
    exact blocks_mem.mpr ⟨b,hb,a*s,blocks_mem.mpr ⟨a,ha,s,hs,rfl⟩,by ring⟩
  intro h
  obtain ⟨b,hb,z,hz,rfl⟩ := blocks_mem.mp h
  obtain ⟨a,ha,s,hs,rfl⟩ := blocks_mem.mp hz
  exact blocks_mem.mpr ⟨a*b,blocks_mem.mpr ⟨a,ha,b,hb,rfl⟩,s,hs,by ring⟩

theorem blocks_union (A B S : Targets) : blocks (A ∪ B) S = blocks A S ∪ blocks B S := by
  ext x
  simp only [blocks_mem,mem_union]
  grind

theorem mass_upper {T S : Targets} (p : Pos T) (q : Pos S) :
    mass (blocks T S) ≤ recip T * mass S := by
  let K := ∏ i ∈ blocks T S, i
  have pk : 0 < K := prod_pos (blocks_pos p q)
  have bd : blocks T S ⊆ K.divisors :=
    fun _ hx => Nat.mem_divisors.mpr ⟨dvd_prod_of_mem (fun i => i) hx,pk.ne'⟩
  let C := fun d => S.image (d*·)
  have cd (d) (hd : d ∈ T) : C d ⊆ K.divisors := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact bd (blocks_mem.mpr ⟨d,hd,x,hx,rfl⟩)
  have u : blocks T S ⊆ T.biUnion C := by
    intro y hy
    obtain ⟨d,hd,x,hx,rfl⟩ := blocks_mem.mp hy
    exact mem_biUnion.mpr ⟨d,hd,mem_image_of_mem _ hx⟩
  refine (cost_cover pk T C bd cd u).trans_eq ?_
  rw [recip,sum_mul]
  apply sum_congr rfl
  intro d hd
  dsimp only [C]
  rw [scale_mass (p _ hd),one_div,div_eq_mul_inv,mul_comm]

theorem mass_union {A B : Targets} (p : Pos A) (q : Pos B) :
    mass (A ∪ B) ≤ mass A + mass B := by
  let K := ∏ i ∈ A ∪ B, i
  have h : Pos (A ∪ B) := by
    intro i hi
    exact (mem_union.mp hi).elim (p i) (q i)
  have pk : 0 < K := prod_pos h
  have bd : A ∪ B ⊆ K.divisors :=
    fun _ hx => Nat.mem_divisors.mpr ⟨dvd_prod_of_mem (fun i => i) hx,pk.ne'⟩
  let C := fun i : ℕ => if i = 0 then A else B
  have cd : ∀ i ∈ ({0,1}:Targets), C i ⊆ K.divisors := by
    intro i _
    dsimp [C]
    split
    · exact subset_union_left.trans bd
    · exact subset_union_right.trans bd
  have m : A ∪ B ⊆ ({0,1}:Targets).biUnion C := by simp [C]
  simpa [C] using cost_cover pk _ C bd cd m

def benefit (S T : Targets) := recip T * price S - mass (blocks T S)/(2*recip S)

theorem benefit_nonneg {S T : Targets} (t : Tile S) (p : Pos T) : 0 ≤ benefit S T := by
  rw [benefit,price,← mul_div_assoc]
  exact sub_nonneg.mpr (div_le_div_of_nonneg_right (mass_upper p t.1)
    (mul_nonneg (by norm_num) (recip_pos t).le))

theorem benefit_union {S A B : Targets} (t : Tile S) (a : Pos A) (b : Pos B) (d : Disjoint A B) :
    benefit S A + benefit S B ≤ benefit S (A ∪ B) := by
  have w : recip (A ∪ B) = recip A + recip B := sum_union d
  have u := div_le_div_of_nonneg_right (mass_union (blocks_pos a t.1) (blocks_pos b t.1))
    (show 0 ≤ 2*recip S from mul_nonneg (by norm_num) (recip_pos t).le)
  rw [add_div] at u
  rw [benefit,benefit,benefit,blocks_union,w]
  linarith

theorem benefit_mono {S A B : Targets} (t : Tile S) (b : Pos B) (s : A ⊆ B) :
    benefit S A ≤ benefit S B := by
  have u := benefit_union t (A:=A) (B:=B \ A) (fun _ h => b _ (s h))
    (fun _ h => b _ (mem_sdiff.mp h).1) (disjoint_left.mpr (fun _ ha hb => (mem_sdiff.mp hb).2 ha))
  rw [union_sdiff_of_subset s] at u
  exact le_trans (le_add_of_nonneg_right (benefit_nonneg t
    (fun _ h => b _ (mem_sdiff.mp h).1))) u

end
end First.Tiles
