import Plans

namespace First
open Finset Progress
noncomputable section

theorem expand (A : Targets) (c : ℕ) (hc : 0 < c) : F (A.image (c * ·)) ≤ F A := by
  suffices ∀ T n, Plan T n → F (T.image (c * ·)) ≤ n from this A _ (best A)
  intro T n h
  induction h with
  | points S => exact (trivialF _).trans card_image_le
  | @line S u q hu hq g =>
    apply cheap (.line (mul_pos (by exact_mod_cast hc : (0:ℝ)<c) hu) hq ?_)
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj⟩ := g y hy
    exact ⟨j,by dsimp only at hj ⊢; rw [mul_assoc,hj,Nat.cast_mul]⟩
  | join _ _ ih jh =>
    rw [image_union]
    exact (sub _ _).trans (Nat.add_le_add ih jh)

theorem transport {A B : Targets} (f : ℕ → ℕ)
    (inj : Set.InjOn f ↑A) (subm : ∀ x ∈ A, f x ∈ B)
    (line : ∀ S ⊆ A, ∀ u q : ℝ, 0 < u → 1 < q →
      (∀ x ∈ S, (f x:ℝ) ∈ GP u q) → F S ≤ 2) : F A ≤ F B := by
  suffices ∀ T n, Plan T n → ∀ S ⊆ A, (∀ x ∈ S, f x ∈ T) → F S ≤ n from
    this B _ (best B) A Subset.rfl subm
  intro T n p
  induction p with
  | points T =>
    intro S h s
    have b : S.image f ⊆ T := by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact s _ hy
    have e := card_image_of_injOn (s := S) (f := f)
      (fun _ hx _ hy eq => inj (h hx) (h hy) eq)
    exact (trivialF S).trans (e.ge.trans (card_le_card b))
  | @line T u q hu hq onT =>
    exact fun S h s => line S h u q hu hq (fun x hx => onT _ (s x hx))
  | @join T U m n _ _ ih jh =>
    intro S h s
    let V := S.filter fun x => f x ∈ T
    let W := S.filter fun x => f x ∈ U
    have b : S ⊆ V ∪ W := by
      intro x hx
      rcases mem_union.mp (s x hx) with z|z
      · exact mem_union_left _ (mem_filter.mpr ⟨hx,z⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hx,z⟩)
    exact (mono b).trans ((sub _ _).trans (Nat.add_le_add
      (ih V ((filter_subset _ _).trans h) fun _ hx => (mem_filter.mp hx).2)
      (jh W ((filter_subset _ _).trans h) fun _ hx => (mem_filter.mp hx).2)))

theorem shrinkLine {S : Targets} {f : ℕ → ℕ} {u q c : ℝ}
    (hc : 0 < c) (hu : 0 < u) (hq : 1 < q)
    (e : ∀ x ∈ S, (x:ℝ) = c*(f x:ℝ))
    (onS : ∀ x ∈ S, (f x:ℝ) ∈ GP u q) : F S ≤ 2 := by
  apply cheap (.line (mul_pos hc hu) hq ?_)
  intro x hx
  obtain ⟨j,hj⟩ := onS _ hx
  exact ⟨j,by dsimp only at hj ⊢; rw [mul_assoc,hj,← e x hx]⟩

theorem scale (A : Targets) (c : ℕ) (hc : 0 < c) : F (A.image (c * ·)) = F A := by
  apply le_antisymm (expand A c hc)
  refine transport (c * ·) (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hc h)
    (fun _ hx => mem_image_of_mem _ hx) ?_
  intro S _ u q hu hq g
  have pc : (0:ℝ) < c := by exact_mod_cast hc
  refine shrinkLine (inv_pos.mpr pc) hu hq ?_ g
  intro x _
  rw [Nat.cast_mul,inv_mul_cancel_left₀ pc.ne']

def fibre (t : ℕ → ℕ) (i : ℕ) (A : Targets) := A.filter fun x => t x = i

theorem split_le (t : ℕ → ℕ) (I A : Targets)
    (rigid : ∀ S ⊆ A, ∀ u q, On S u q → 2 < S.card →
      ∀ x ∈ S, ∀ y ∈ S, t x = t y) : ∑ i ∈ I, F (fibre t i A) ≤ F A := by
  have loose (S : Targets) : ∑ i ∈ I, F (fibre t i S) ≤ S.card := by
    apply (sum_le_sum fun i _ => trivialF (fibre t i S)).trans
    unfold fibre
    rw [sum_card_fiberwise_eq_card_filter]
    exact card_filter_le _ _
  suffices ∀ T n, Plan T n → ∀ S ⊆ A, S ⊆ T → ∑ i ∈ I, F (fibre t i S) ≤ n from
    this A _ (best A) A Subset.rfl Subset.rfl
  intro T n p
  induction p with
  | points T => exact fun S _ h => (loose S).trans (card_le_card h)
  | @line T u q hu hq onT =>
    intro S h g
    rcases le_or_gt S.card 2 with sz|sz
    · exact (loose S).trans sz
    obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < S.card)
    have w : On S u q := fun y hy => onT y (g hy)
    have e := rigid S h u q w sz
    by_cases mem : t x ∈ I
    · rw [sum_eq_single_of_mem (t x) mem]
      · exact cheap (.line hu hq (fun y hy => w y (mem_filter.mp hy).1))
      intro i _ ne
      have z : fibre t i S = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy =>
        ne ((mem_filter.mp hy).2.symm.trans (e y (mem_filter.mp hy).1 x hx))
      simp [z]
    · apply le_trans (b := 0) _ (Nat.zero_le _)
      apply le_of_eq
      apply sum_eq_zero
      intro i hi
      have z : fibre t i S = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro y hy
        have eq := (e x hx y (mem_filter.mp hy).1).trans (mem_filter.mp hy).2
        exact mem (eq.symm ▸ hi)
      simp [z]
  | @join T U m n _ _ ih jh =>
    intro S h g
    have z := Nat.add_le_add (ih (S ∩ T) (inter_subset_left.trans h) inter_subset_right)
      (jh (S ∩ U) (inter_subset_left.trans h) inter_subset_right)
    rw [← sum_add_distrib] at z
    apply le_trans _ z
    apply sum_le_sum
    intro i _
    apply le_trans _ (sub _ _)
    apply mono
    intro x hx
    obtain ⟨hx,eq⟩ := mem_filter.mp hx
    rcases mem_union.mp (g hx) with a|a
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_inter.mpr ⟨hx,a⟩,eq⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_inter.mpr ⟨hx,a⟩,eq⟩)

end
end First
