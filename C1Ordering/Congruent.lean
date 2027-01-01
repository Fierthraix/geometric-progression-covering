import Table
namespace First.Spectrum
open Finset ReverseCover
noncomputable section
open scoped Classical

def available (M a b n : ℕ) := (represented M n).filter (fun x => x ≡ a [MOD b])

theorem restricted_fibre {M t n : ℕ} (hm : 0 < M) (a b : ℕ) (ht : t ∈ rough M n) :
    fibre (part M) t (available M a b n) = (bucket M a b t (n/t)).image (t*·) := by
  ext x
  constructor
  · intro hx
    obtain ⟨m,e⟩ := mem_filter.mp hx
    obtain ⟨v,w⟩ := mem_filter.mp m
    have l : x ∈ fibre (part M) t (represented M n) := mem_filter.mpr ⟨v,e⟩
    rw [fibre_rep hm ht] at l
    obtain ⟨y,hy,rfl⟩ := mem_image.mp l
    exact mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,w⟩,rfl⟩
  intro hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  obtain ⟨m,w⟩ := mem_filter.mp hy
  have h : t*y ∈ fibre (part M) t (represented M n) := by
    rw [fibre_rep hm ht]
    exact mem_image_of_mem _ m
  obtain ⟨v,e⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨v,w⟩,e⟩

theorem table_eq {M : ℕ} (hm : 0 < M) (a b n : ℕ) :
    table M a b n = ∑ t ∈ rough M n, F (fibre (part M) t (available M a b n)) := by
  apply sum_congr rfl
  intro i hi
  rw [restricted_fibre hm _ _ hi,scale _ _ (mem_Icc.mp (mem_filter.mp hi).1).1]
  rfl

theorem above {a b : ℕ} (ha : 0 < a) (Y n : ℕ) :
    F (ap a b n) ≤ table (modulus Y b) a b (b*n) + (smallLoss Y b (b*n)).card + a := by
  let M := modulus Y b
  let A := available M a b (b*n)
  let R := (Icc 1 (b*n)).filter (fun x => x ≡ a [MOD b])
  have sub : ap a b n ⊆ R ∪ Ioc (b*n) (b*n+a) := by
    intro x hx
    obtain ⟨i,r,rfl⟩ := mem_image.mp hx
    have u := Nat.mul_le_mul_left b (mem_range.mp r).le
    by_cases e : a+b*i ≤ b*n
    · apply mem_union_left
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,e⟩,?_⟩
      simp
    exact mem_union_right _ (mem_Ioc.mpr (by omega))
  have s : R ⊆ A ∪ smallLoss Y b (b*n) := by
    intro x hx
    obtain ⟨r,c⟩ := mem_filter.mp hx
    by_cases e : regular M x
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨r,e⟩,c⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨r,e⟩)
  have f : F A ≤ table M a b (b*n) := by
    rw [table_eq (modpos Y b)]
    apply le_trans _ (multi _ _)
    apply mono
    intro x hx
    obtain ⟨r,c⟩ := mem_filter.mp (mem_filter.mp hx).1
    obtain ⟨p,l⟩ := mem_Icc.mp r
    exact mem_biUnion.mpr ⟨part M x,mem_filter.mpr
      ⟨mem_Icc.mpr ⟨partpos M p,(part_le _ _).trans l⟩,c⟩,mem_filter.mpr ⟨hx,rfl⟩⟩
  have w := union_le sub
  rw [Nat.card_Ioc,Nat.add_sub_cancel_left] at w
  exact w.trans (Nat.add_le_add_right ((union_le s).trans (Nat.add_le_add_right f _)) _)

theorem below {a b Y : ℕ} (ha : 0 < a) (co : a.Coprime b) (hY : 0 < Y) (n : ℕ) :
    table (modulus Y b) a b (b*n) ≤ F (ap a b n) + a + (largeLoss Y (b*n)).card := by
  let M := modulus Y b
  let W := (available M a b (b*n)).filter (Retained Y)
  let B := largeLoss Y (b*n)
  let I := rough M (b*n)
  have s : W ⊆ ap a b n ∪ Icc 1 a := by
    intro x hx
    obtain ⟨h,c⟩ := mem_filter.mp (mem_filter.mp hx).1
    obtain ⟨p,u⟩ := mem_Icc.mp (mem_filter.mp h).1
    by_cases l : a ≤ x
    · exact mem_union_left _ (member_ap ha l u c)
    exact mem_union_right _ (mem_Icc.mpr ⟨p,by omega⟩)
  have fs : F W ≤ F (ap a b n) + a := by simpa [Nat.card_Icc] using union_le s
  have rigid : ∀ S ⊆ W, ∀ u q, On S u q → 2 < S.card →
      ∀ x ∈ S, ∀ y ∈ S, part M x = part M y := by
    intro S g u q onS sz x hx y hy
    have r (v) (hv : v ∈ S) : Retained Y v := (mem_filter.mp (g hv)).2
    have reg (v) (hv : v ∈ S) : regular M v :=
      (mem_filter.mp (mem_filter.mp (mem_filter.mp (g hv)).1).1).2
    have cp (v) (hv : v ∈ S) : v.Coprime b :=
      (mem_filter.mp (mem_filter.mp (g hv)).1).2.gcd_eq.trans co.gcd_eq_one
    exact rough_eq hY (r x hx).1 (r y hy).1 (cp x hx) (cp y hy) (reg x hx) (reg y hy)
      (confined S r onS sz x hx y hy)
  have ub : ∑ i ∈ I, (fibre (part M) i B).card ≤ B.card := by
    unfold fibre
    rw [sum_card_fiberwise_eq_card_filter]
    exact card_filter_le _ _
  rw [table_eq (modpos Y b)]
  apply le_trans _ (Nat.add_le_add ((split_le (part M) I W rigid).trans fs) ub)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  apply union_le
  intro x hx
  obtain ⟨v,e⟩ := mem_filter.mp hx
  by_cases r : Retained Y x
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨v,r⟩,e⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp v).1).1,r⟩,e⟩)

end
end First.Spectrum

