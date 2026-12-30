import Coding
namespace First
open Finset Filter Topology ReverseCover

theorem price_union (S T : Targets) (P Q : Finset Targets) :
    price (S ∪ T) (P ∪ Q) ≤ price S P + price T Q := by
  have h : (S ∪ T) \ (P ∪ Q).biUnion id ⊆
      (S \ P.biUnion id) ∪ (T \ Q.biUnion id) := by
    intro x hx
    obtain ⟨a,b⟩ := Finset.mem_sdiff.mp hx
    rcases mem_union.mp a with u|u
    · apply mem_union_left
      apply Finset.mem_sdiff.mpr
      refine ⟨u,fun t => ?_⟩
      obtain ⟨p,hp,g⟩ := mem_biUnion.mp t
      exact b (mem_biUnion.mpr ⟨p,mem_union_left _ hp,g⟩)
    · apply mem_union_right
      apply Finset.mem_sdiff.mpr
      refine ⟨u,fun t => ?_⟩
      obtain ⟨q,hq,g⟩ := mem_biUnion.mp t
      exact b (mem_biUnion.mpr ⟨q,mem_union_right _ hq,g⟩)
  have u := (card_le_card h).trans (card_union_le _ _)
  have v := card_union_le P Q
  unfold price
  omega

theorem finite_correct {M : ℕ} {A : Targets} (bd : A ⊆ Icc 1 M) : solve M A = F A := by
  apply le_antisymm
  · have ex (S n) (h : Plan S n) : S ⊆ A →
        ∃ P ⊆ dictionary M A, price S P ≤ n := by
      induction h with
      | points S => exact fun _ => ⟨∅,empty_subset _,by simp [price]⟩
      | @line S u q _ hq g =>
        intro s
        by_cases sz : 2 < S.card
        · obtain ⟨B,hb,v⟩ := encode s bd hq g sz
          exact ⟨{B},singleton_subset_iff.mpr hb,by simp [price,sdiff_eq_empty_iff_subset.mpr v]⟩
        · exact ⟨∅,empty_subset _,by simp [price]; omega⟩
      | @join S T m n _ _ ih jh =>
        intro s
        obtain ⟨P,p,hp⟩ := ih (subset_union_left.trans s)
        obtain ⟨Q,q,hq⟩ := jh (subset_union_right.trans s)
        exact ⟨P∪Q,union_subset p q,(price_union _ _ _ _).trans (Nat.add_le_add hp hq)⟩
    obtain ⟨P,h,u⟩ := ex _ _ (best A) Subset.rfl
    exact (inf'_le (price A) (mem_powerset.mpr h)).trans u
  · apply le_inf'
    intro P hp
    have h : A ⊆ (P.biUnion id) ∪ (A \ P.biUnion id) := by
      intro x hx
      by_cases e : x ∈ P.biUnion id
      · exact mem_union_left _ e
      · exact mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx,e⟩)
    apply (union_le h).trans
    apply Nat.add_le_add_right
    have t (B) (hb : B ∈ P) : F (id B) ≤ 2 := decode (mem_powerset.mp hp hb)
    exact (multi _ _).trans ((sum_le_sum t).trans (by simp [mul_comm]))

/-- An exhaustive rational approximation, defined entirely by finite operations.
The bounds make this computable in principle, with no efficiency claim. -/
def numerator (M : ℕ) : ℕ :=
  ∑ t ∈ rough M (M*M), solve M (localSet M (M*M/t))

def approxC (Y : ℕ) : ℚ :=
  let M := modulus Y 1
  (numerator M:ℚ)/(2*((M:ℚ)*M))

theorem numerator_eq {M : ℕ} (hm : 0 < M) : numerator M = model M (M*M) := by
  apply sum_congr rfl
  intro t _
  apply finite_correct
  intro x hx
  obtain ⟨h,d⟩ := mem_filter.mp hx
  exact mem_Icc.mpr ⟨(mem_Icc.mp h).1,Nat.le_of_dvd hm d⟩

theorem executable_estimate (Y : ℕ) (hy : 0 < Y) :
    |C₁ - (approxC Y:ℝ)| ≤ 1/(2*(Y:ℝ)) := by
  have e : (approxC Y:ℝ) = slope (modulus Y 1)/2 := by
    unfold approxC slope sample
    dsimp only
    rw [numerator_eq (modpos Y 1)]
    push_cast
    ring
  rw [e]
  exact finite_estimate Y hy

theorem exact_limit : Tendsto (fun Y => (approxC Y:ℝ)) atTop (𝓝 C₁) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have t := tendsto_natCast_atTop_atTop.const_div_atTop ((1:ℝ)/2)
  filter_upwards [eventually_gt_atTop (0:ℕ),t.eventually (gt_mem_nhds he)] with Y hy h
  rw [dist_comm,Real.dist_eq]
  apply (executable_estimate Y hy).trans_lt
  exact lt_of_eq_of_lt (show 1/(2*(Y:ℝ)) = 1/2/Y by ring) h

/-- A single statement combining the original extremum, the ordinary limit and
a finite approximation with a uniform error estimate. -/
theorem first_constant :
    IsLeast Rates C₁ ∧ Tendsto (rate 1 1) atTop (𝓝 C₁) ∧
      Tendsto (fun Y => (approxC Y:ℝ)) atTop (𝓝 C₁) ∧
      ∀ Y : ℕ, 0 < Y → |C₁ - (approxC Y:ℝ)| ≤ 1/(2*(Y:ℝ)) :=
  ⟨attained.1,attained.2,exact_limit,executable_estimate⟩

end First
