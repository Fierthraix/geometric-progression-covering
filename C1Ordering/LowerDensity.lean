import Mean
namespace First.Ordering
open Finset Filter
noncomputable section
open scoped Classical

def positiveDensity (P : ℕ → Prop) : Prop :=
  ∃ K : ℕ, 0 < K ∧ ∀ᶠ N in atTop, N ≤ K*((range N).filter P).card

theorem positiveDensity.mono {P Q : ℕ → Prop} (h : positiveDensity P) (s : ∀ i, P i → Q i) :
    positiveDensity Q := by
  obtain ⟨K,k,g⟩ := h
  refine ⟨K,k,?_⟩
  filter_upwards [g] with n u
  exact u.trans (Nat.mul_le_mul_left _ (card_le_card (monotone_filter_right _ (fun i _ => s i))))

theorem density_transfer {P : ℕ → Prop} {M : ℕ} (m : 0 < M) (a : ℕ)
    (h : ∀ᶠ N in atTop, N ≤ 2*((range N).filter fun t => P (a+M*t)).card) :
    positiveDensity P := by
  obtain ⟨L,u⟩ := eventually_atTop.mp h
  refine ⟨8*M,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2*a),eventually_ge_atTop ((L+1)*(2*M))] with n ha hn
  let j := n/(2*M)
  have v : L+1 ≤ j := (Nat.le_div_iff_mul_le (by positivity)).mpr hn
  have z : 2*M*j ≤ n := Nat.mul_div_le _ _
  have c : ((range j).filter fun t => P (a+M*t)).card ≤ ((range n).filter P).card := by
    refine card_le_card_of_injOn (fun t => a+M*t) ?_
      (show Function.Injective (fun t => a+M*t) from fun i j e =>
        mul_left_cancel₀ m.ne' (Nat.add_left_cancel e)).injOn
    intro t ht
    obtain ⟨g,p⟩ := mem_filter.mp ht
    have q := Nat.mul_lt_mul_of_pos_left (mem_range.mp g) m
    refine mem_filter.mpr ⟨mem_range.mpr ?_,p⟩
    rw [mul_assoc] at z
    change a+M*t < n
    omega
  have f := (u j (by omega)).trans (Nat.mul_le_mul_left 2 c)
  have l : n < (j+1)*(2*M) := (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self j)
  have t : j+1 ≤ 4*((range n).filter P).card := by omega
  exact l.le.trans ((Nat.mul_le_mul_right _ t).trans_eq (by ring))

theorem many_clean {k R : ℕ} (r : 0 < R) (l : 12*k ≤ R) (U V : ℕ → ℕ) :
    ∀ᶠ n in atTop, n ≤ 2*((range n).filter fun t =>
      ∀ i < k, exposure R (U i) (V i) t ≤ 1/2).card := by
  let E := fun i t => exposure R (U i) (V i) t
  let W := fun t => ∑ i ∈ range k, E i t
  let P := fun t => ∀ i < k, E i t ≤ 1/2
  have ev : ∀ᶠ n : ℕ in atTop, ∀ i ∈ range k,
      ∑ t ∈ range n, E i t ≤ 3*n/(R:ℝ) :=
    (eventually_all_finset _).mpr fun _ _ => average r _ _
  filter_upwards [ev] with n g
  have nn (i t) : 0 ≤ E i t := by unfold E exposure mass; positivity
  have z : ∑ t ∈ range n, W t ≤ n/4 := by
    unfold W
    rw [sum_comm]
    refine (sum_le_sum g).trans ?_
    rw [sum_const,nsmul_eq_mul,card_range]
    have h : 12*(k:ℝ) ≤ R := by exact_mod_cast l
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) n)]
  let T := (range n).filter fun t => ¬P t
  have h : ∑ _ ∈ T, (1:ℝ)/2 ≤ n/4 := by
    refine le_trans ?_ z
    have s : T ⊆ range n := filter_subset _ _
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg s
      (fun t _ _ => sum_nonneg (fun i _ => nn i t)))
    apply sum_le_sum
    intro t ht
    have a := (mem_filter.mp ht).2
    unfold P at a
    push Not at a
    obtain ⟨i,w,u⟩ := a
    exact u.le.trans (single_le_sum (fun j _ => nn j t) (mem_range.mpr w))
  rw [sum_const,nsmul_eq_mul] at h
  have t : 2*T.card ≤ n := by exact_mod_cast (show 2*(T.card:ℝ) ≤ n by linarith)
  have g := card_filter_add_card_filter_not (s:=range n) P
  rw [card_range] at g
  change n ≤ 2*((range n).filter P).card
  change 2*((range n).filter fun t => ¬P t).card ≤ n at t
  omega

end
end First.Ordering
