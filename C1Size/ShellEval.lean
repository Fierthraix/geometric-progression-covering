import Weighted
namespace First.Shell
open Finset

def test (Y a : ℕ) (D : Targets) (h x : ℕ) : Bool := decide
  ((∀ p ∈ Icc 2 Y, ¬p^a ∣ x) ∧ 0 < x ∧ (h < degree D x → ∀ p ∈ D, x.factorization p < 2))

def localEval (Y a : ℕ) (D : Targets) (h M : ℕ) (S : Targets) :=
  let A := S.filter fun x => test Y a D h x
  let B := S.filter fun x => ¬test Y a D h x
  (∑ i ∈ A.image (key D h), Sparse.evaluate M (A.filter fun x => key D h x = i)) + B.card

theorem eval_charge {M : ℕ} (Y a : ℕ) (D : Targets) (h : ℕ)
    {S : Targets} (bd : S ⊆ Icc 1 M) : localEval Y a D h M S = charge Y a D h S := by
  classical
  have u : (S.filter fun x => test Y a D h x) = accepted Y a D h S := by
    ext x
    simp only [accepted,mem_filter,test,decide_eq_true_eq,keep,bounded,ok]
  have v : (S.filter fun x => ¬test Y a D h x) = localMiss Y a D h S := by
    ext x
    simp [test,localMiss,keep,bounded,ok]
  unfold localEval
  rw [u,v,charge,classes]
  dsimp only
  congr 1
  apply sum_congr rfl
  intro i _
  exact Sparse.evaluate_correct ((filter_subset _ _).trans ((filter_subset _ _).trans bd))

def run (Y Z a k : ℕ) : ℚ :=
  let M := modulus Z 1
  evaluate M (fun s => localEval Y a (between Y Z) (k+1) M (M.divisors.filter fun d => d ≤ s))

theorem run_eq (Y Z a k : ℕ) : run Y Z a k = estimate Y Z a k := by
  let M := modulus Z 1
  let D := between Y Z
  let W := fun S => (charge Y a D (k+1) S : ℚ)
  have hm : 0 < M := modpos Z 1
  have v (s : ℕ) : (M.divisors.filter fun d => d ≤ s) = localSet M s := by
    ext i
    constructor
    · intro h
      obtain ⟨u,b⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors u,b⟩,(Nat.mem_divisors.mp u).1⟩
    · intro h
      obtain ⟨u,b⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨b,hm.ne'⟩,(mem_Icc.mp u).2⟩
  have bd (s) : localSet M s ⊆ Icc 1 M := by
    intro i hi
    obtain ⟨u,b⟩ := mem_filter.mp hi
    exact mem_Icc.mpr ⟨(mem_Icc.mp u).1,Nat.le_of_dvd hm b⟩
  have z : W ∅ = 0 := by simp [W,charge,classes,accepted,localMiss]
  change evaluate M (fun s => localEval Y a D (k+1) M (M.divisors.filter fun d => d ≤ s)) =
    (total Y a D (k+1) M (M*M):ℚ)/(2*((M:ℚ)*M))
  rw [total,Nat.cast_sum,weighted hm W z,evaluate,prefixMass]
  congr 1
  apply sum_congr rfl
  intro s hs
  rw [v,v,eval_charge Y a D _ (bd _),eval_charge Y a D _ (bd _),previous_set hs]

def compute (Y k : ℕ) := run Y (ceilingZ Y k) (cap Y k) (2*k)

theorem compute_eq (Y k : ℕ) : compute Y k = accelerated Y k := run_eq _ _ _ _

theorem computed_bound {Y : ℕ} (hy : 4 ≤ Y) (k : ℕ) :
    |(compute Y k:ℝ) - sInf Source.values| ≤ constant k / (Y*(Real.log Y)^(k+1)) := by
  rw [compute_eq,Source.all_values]
  exact arbitrary_log_gain hy k

end First.Shell
