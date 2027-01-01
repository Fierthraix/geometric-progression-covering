import Proportional
namespace First.Ordering
open Filter Spectrum
noncomputable section

theorem affine_criterion (k : ℕ) (A B : ℕ → ℕ) (p : ∀ i < k, 0 < A i) :
    (∀ C : ℝ, 0 < C → positiveDensity fun n =>
      0 < n ∧ ∀ i j, i < j → j < k →
        C*(1/2-H (A j*n+B j)) < 1/2-H (A i*n+B i)) ↔
      ∀ i j, i < j → j < k → A i*B j ≠ A j*B i :=
  patterns_iff p

theorem permuted (k : ℕ) (u : ℕ → ℕ)
    (inj : ∀ i j, i < j → j < k → u i ≠ u j) :
    positiveDensity fun n => 0 < n ∧ ∀ i j, i < j → j < k → H (n+u i) < H (n+u j) := by
  have f := (affine_criterion k (fun _ => 1) u (by intros; exact one_pos)).mpr
    (fun i j ij hj => by simpa using (inj i j ij hj).symm)
  apply (f 1 one_pos).mono
  intro n g
  refine ⟨g.1,?_⟩
  intro i j l r
  simpa using g.2 i j l r

theorem consecutive (k : ℕ) (σ : Equiv.Perm (Fin k)) :
    positiveDensity fun n => 0 < n ∧ ∀ i j : Fin k, i < j →
      H (n+(σ i).val) < H (n+(σ j).val) := by
  let u := fun i : ℕ => if h : i < k then (σ ⟨i,h⟩).val else 0
  have h (i : Fin k) : u i = (σ i).val := by simp [u]
  have g (i j) (l : i < j) (r : j < k) : u i ≠ u j := by
    have x := h ⟨i,l.trans r⟩
    have y := h ⟨j,r⟩
    change u i = _ at x
    change u j = _ at y
    rw [x,y]
    exact fun e => l.ne (congrArg Fin.val (σ.injective (Fin.ext e)))
  apply (permuted k u g).mono
  intro n hn
  refine ⟨hn.1,?_⟩
  intro i j l
  rw [← h i,← h j]
  exact hn.2 i j l j.isLt

end
end First.Ordering
