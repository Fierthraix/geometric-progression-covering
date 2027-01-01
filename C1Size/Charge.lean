import ShellLoss
namespace First.Shell
open Finset ReverseCover
noncomputable section
open scoped Classical

def accepted (Y a : ℕ) (D : Targets) (h : ℕ) (S : Targets) :=
  S.filter (keep Y a D h)

def classes (D : Targets) (h : ℕ) (S : Targets) :=
  ∑ i ∈ S.image (key D h), F (fibre (key D h) i S)

def charge (Y a : ℕ) (D : Targets) (h : ℕ) (S : Targets) :=
  classes D h (accepted Y a D h S) + (localMiss Y a D h S).card

theorem classes_eq {D : Targets} {h : ℕ} {S : Targets} (all : ∀ x ∈ S, ok D h x) :
    classes D h S = F S := by
  refine le_antisymm (split_le _ _ _ ?_) ?_
  · intro T s u q onT sz
    exact rigid T (fun x hx => all x (s hx)) onT sz
  · apply le_trans _ (multi _ _)
    apply mono
    exact fun x hx => mem_biUnion.mpr ⟨key D h x,mem_image_of_mem _ hx,mem_filter.mpr ⟨hx,rfl⟩⟩

theorem charge_bounds (Y a : ℕ) (D : Targets) (h : ℕ) (S : Targets) :
    F S ≤ charge Y a D h S ∧ charge Y a D h S ≤ F S + (localMiss Y a D h S).card := by
  rw [charge,classes_eq (fun x hx => (mem_filter.mp hx).2.2)]
  refine ⟨union_le ?_,Nat.add_le_add_right (mono (filter_subset _ _)) _⟩
  intro x hx
  by_cases b : keep Y a D h x
  · exact mem_union_left _ (mem_filter.mpr ⟨hx,b⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨hx,b⟩)

def total (Y a : ℕ) (D : Targets) (h M n : ℕ) :=
  ∑ t ∈ rough M n, charge Y a D h (localSet M (n/t))

theorem total_bounds {M : ℕ} (hm : 0 < M) (Y a : ℕ) (D : Targets) (h n : ℕ) :
    model M n ≤ total Y a D h M n ∧
    total Y a D h M n ≤ model M n + (missed Y a D h n).card := by
  constructor
  · exact sum_le_sum fun t _ => (charge_bounds Y a D h (localSet M (n/t))).1
  · apply le_trans _ (Nat.add_le_add_left (total_miss hm Y a D h n) _)
    rw [model,← sum_add_distrib]
    exact sum_le_sum fun t _ => (charge_bounds _ _ _ _ _).2

def estimate (Y Z a k : ℕ) : ℚ :=
  let M := modulus Z 1
  (total Y a (between Y Z) (k+1) M (M*M):ℚ)/(2*((M:ℚ)*M))

theorem estimate_bounds (Y Z a k : ℕ) :
    (approxC Z:ℝ) ≤ (estimate Y Z a k:ℝ) ∧
    (estimate Y Z a k:ℝ) ≤ (approxC Z:ℝ) +
      (mass (between Y Z)^k*squares (between Y Z) + Y/2^a)/2 := by
  let M := modulus Z 1
  let D := between Y Z
  let n := M*M
  let e := mass D^k*squares D + Y/2^a
  have p : (0:ℝ) < n := by exact_mod_cast Nat.mul_pos (modpos Z 1) (modpos Z 1)
  obtain ⟨i,j⟩ := total_bounds (modpos Z 1) Y a D (k+1) n
  have u : (model M n:ℝ) ≤ total Y a D (k+1) M n := by exact_mod_cast i
  have v : (total Y a D (k+1) M n:ℝ) ≤ (model M n:ℝ) + n*e := by
    refine (Nat.cast_le.mpr j).trans ?_
    rw [Nat.cast_add]
    exact add_le_add (le_refl _) (missed_bound (fun p hp => (between_pr Y Z p hp).1) Y a k n)
  unfold approxC estimate
  dsimp only
  rw [numerator_eq (modpos Z 1)]
  push_cast
  rw [← Nat.cast_mul]
  change (model M n:ℝ)/(2*n) ≤ (total Y a D (k+1) M n:ℝ)/(2*n) ∧
    (total Y a D (k+1) M n:ℝ)/(2*n) ≤ (model M n:ℝ)/(2*n) + e/2
  constructor <;> field_simp <;> linarith

theorem estimate_error {Y Z : ℕ} (hy : 1 < Y) (yz : Y ≤ Z) (a k : ℕ) :
    |(estimate Y Z a k:ℝ) - C₁| ≤ Real.log 4/(Z*Real.log Z) +
      (mass (between Y Z)^k*squares (between Y Z) + Y/2^a)/2 := by
  obtain ⟨i,j⟩ := estimate_bounds Y Z a k
  obtain ⟨b,c⟩ := abs_le.mp (log_error (hy.trans_le yz))
  rw [abs_le]
  constructor <;> linarith

end
end First.Shell

