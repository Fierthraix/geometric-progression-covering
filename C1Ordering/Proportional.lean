import Simultaneous
namespace First.Ordering
open Finset Filter Spectrum
noncomputable section
open scoped Classical

theorem positiveDensity.arbitrarily {P : ℕ → Prop} (h : positiveDensity P) (N : ℕ) :
    ∃ n ≥ N, P n := by
  obtain ⟨K,_,g⟩ := h
  obtain ⟨m,e,l⟩ := (g.and (eventually_gt_atTop (K*N))).exists
  by_contra! v
  have s : (range m).filter P ⊆ range N :=
    fun i hi => mem_range.mpr (lt_of_not_ge fun a => v i a (mem_filter.mp hi).2)
  exact l.not_ge (e.trans (Nat.mul_le_mul_left K ((card_le_card s).trans_eq (card_range N))))

theorem factors_rich (m : ℕ) : rich 0 m.primeFactors :=
  fun _ hp => ⟨(Nat.prime_of_mem_primeFactors hp).pos,Nat.prime_of_mem_primeFactors hp⟩

theorem density_pos (m : ℕ) : 0 < densityFactor m := fee_pos (factors_rich _)

theorem density_super {m n : ℕ} (p : 0 < m) (q : 0 < n) :
    densityFactor m * densityFactor n ≤ densityFactor (m*n) := by
  have g : (m.totient:ℝ)*n.totient ≤ (m*n : ℕ).totient := by
    exact_mod_cast Nat.totient_super_multiplicative m n
  rw [fee_formula,fee_formula,fee_formula,Nat.cast_mul] at g
  unfold densityFactor
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (m:ℝ)*n)
  linarith

theorem proportional_bound {x y B : ℕ} (px : 0 < x) (py : 0 < y) (pb : 0 < B)
    (d : y ∣ B*x)
    (u : (x:ℝ)*deficit x ≤ densityFactor x)
    (v : densityFactor y ≤ 1152*(y:ℝ)*deficit y) :
    deficit x ≤ (1152*B/densityFactor B)*deficit y := by
  have f : densityFactor (B*x) ≤ densityFactor y :=
    fee_antitone (factors_rich _) (Nat.primeFactors_mono d (Nat.mul_pos pb px).ne')
  have l : (y:ℝ) ≤ B*(x:ℝ) := by exact_mod_cast Nat.le_of_dvd (Nat.mul_pos pb px) d
  have a := mul_le_mul_of_nonneg_left u (density_pos B).le
  have w := (density_super pb px).trans (f.trans v)
  have t := mul_le_mul_of_nonneg_right l (sub_pos.mpr (strict_half py)).le
  change (y:ℝ)*deficit y ≤ B*(x:ℝ)*deficit y at t
  rw [div_mul_eq_mul_div,le_div_iff₀ (density_pos B)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (x:ℝ))
  linarith

variable {k i j : ℕ} {A B : ℕ → ℕ}

def patterns (k : ℕ) (A B : ℕ → ℕ) :=
  ∀ C : ℝ, 0 < C → positiveDensity (fun n => 0 < n ∧ ∀ i j, i < j → j < k →
    C*deficit (form A B j n) < deficit (form A B i n))

theorem necessary (p : ∀ i < k, 0 < A i) (h : patterns k A B) (l : i < j) (r : j < k) :
    A i*B j ≠ A j*B i := by
  intro e
  have pj := p j r
  have pi := p i (l.trans r)
  obtain ⟨N,g⟩ := eventually_atTop.mp eventual_comparison
  obtain ⟨n,q,pn,m⟩ := (h (1152*A j/densityFactor (A j)) (div_pos (by positivity) (density_pos _))).arbitrarily N
  have x : n ≤ form A B i n := (Nat.le_mul_of_pos_left n pi).trans (Nat.le_add_right _ _)
  have y : n ≤ form A B j n := (Nat.le_mul_of_pos_left n pj).trans (Nat.le_add_right _ _)
  have d : form A B j n ∣ A j * form A B i n := by
    refine ⟨A i,?_⟩
    unfold form
    rw [mul_add,← e]
    ring
  exact (m i j l r).not_ge (proportional_bound (pn.trans_le x) (pn.trans_le y) pj d
    (g _ (q.trans x)).2 (g _ (q.trans y)).1)

theorem patterns_iff (p : ∀ i < k, 0 < A i) :
    patterns k A B ↔ ∀ i j, i < j → j < k → A i*B j ≠ A j*B i := by
  refine ⟨fun h _ _ l r => necessary p h l r,?_⟩
  intro h C c
  let D := (range k).sup (fun i => A i + B i) + 1
  have f : Forms k D A B := by
    refine ⟨Nat.succ_pos _,p,fun i hi =>
      (le_sup (f:=fun i => A i+B i) (mem_range.mpr hi)).trans (Nat.le_succ _),?_⟩
    intro i hi j hj ne
    rcases lt_or_gt_of_ne ne with l|l
    · exact h i j l hj
    exact (h j i l hi).symm
  exact simultaneous f c

end
end First.Ordering
