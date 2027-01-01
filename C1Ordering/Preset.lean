import PrimeLists
namespace First.Ordering
open Finset
noncomputable section

def form (A B : ℕ → ℕ) (i n : ℕ) := A i*n+B i

structure Forms (k D : ℕ) (A B : ℕ → ℕ) : Prop where
  d : 0 < D
  pos : ∀ i < k, 0 < A i
  bound : ∀ i < k, A i+B i ≤ D
  distinct : ∀ i < k, ∀ j < k, i ≠ j → A i*B j ≠ A j*B i

variable {R k D i j p n : ℕ} {C : ℝ} {P : ℕ → Targets} {A B : ℕ → ℕ}

theorem Forms.rate (f : Forms k D A B) (i : ℕ) (hi : i < k) (pn : 0 < n) :
    n ≤ form A B i n ∧ form A B i n ≤ D*n := by
  unfold form
  constructor
  · exact (Nat.le_mul_of_pos_left _ (f.pos _ hi)).trans (Nat.le_add_right _ _)
  have h := Nat.mul_le_mul_right n (f.bound i hi)
  rw [add_mul] at h
  exact (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ pn) _).trans h

theorem Forms.small (f : Forms k D A B) (r : D^2 ≤ R) (hi : i < k) (h : R < p) : A i < p :=
  ((Nat.le_add_right _ _).trans (f.bound _ hi)).trans_lt
    (((by nlinarith [f.d] : D ≤ D^2).trans r).trans_lt h)

theorem Forms.unique (f : Forms k D A B) (r : D^2 ≤ R) (hi : i < k) (hj : j < k)
    (h : R < p) (u : p ∣ form A B i n) (v : p ∣ form A B j n) : i = j := by
  have a := (Nat.modEq_zero_iff_dvd.mpr u).mul_left (A j)
  have b := (Nat.modEq_zero_iff_dvd.mpr v).mul_left (A i)
  unfold form at a b
  rw [mul_add,← mul_assoc,mul_zero] at a
  rw [mul_add,← mul_assoc,mul_comm (A i) (A j),mul_zero] at b
  have e := Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) (b.trans a.symm)
  have lt (l) (hl : l < k) (m) (hm : m < k) : A l * B m < p := by
    have g := f.bound _ hl
    have w := f.bound _ hm
    apply lt_of_le_of_lt _ (r.trans_lt h)
    rw [sq]
    exact Nat.mul_le_mul (by omega) (by omega)
  exact of_not_not fun ne => f.distinct i hi j hj ne (e.eq_of_lt_of_lt (lt i hi j hj) (lt j hj i hi))

def period (k : ℕ) (P : ℕ → Targets) := ∏ p ∈ group k P, p

theorem Lists.period_pos (g : Lists R k C P) : 0 < period k P :=
  prod_pos fun p hp => (g.all p hp).2.pos

theorem preset (f : Forms k D A B) (r : D^2 ≤ R) (g : Lists R k C P) (N : ℕ) :
    ∃ a ≥ N, ∀ t, ∀ i < k, ∀ p ∈ P i, p ∣ form A B i (a+period k P*t) := by
  let G := group k P
  have solve (p) (hp : p ∈ G) :
      ∃ m, ∀ i < k, p ∈ P i → p ∣ form A B i m := by
    obtain ⟨j,hj,w⟩ := mem_biUnion.mp hp
    have jn := mem_range.mp hj
    obtain ⟨a,b⟩ := g.prime j jn p w
    obtain ⟨m,u⟩ := solve_digit b (f.pos j jn) (f.small r jn a) (B j)
    refine ⟨m,?_⟩
    intro i hi h
    rcases lt_trichotomy i j with l|e|l
    · exact (disjoint_left.mp (g.apart i j l jn) h w).elim
    · exact e.symm ▸ u
    exact (disjoint_left.mp (g.apart j i l hi) w h).elim
  choose! a ha using solve
  have cop : (G : Set ℕ).Pairwise (fun p q => p.Coprime q) :=
    fun p hp q hq ne => (Nat.coprime_primes (g.all p hp).2 (g.all q hq).2).mpr ne
  let z := Nat.chineseRemainderOfFinset a id G (fun p hp => (g.all p hp).2.ne_zero) cop
  let M := period k P
  refine ⟨z.val+M*N,(Nat.le_mul_of_pos_left N g.period_pos).trans (Nat.le_add_left _ _),?_⟩
  intro t i hi p hp
  have w : p ∈ G := group_mem hi hp
  have l : p ∣ M := dvd_prod_of_mem id w
  have e : z.val+M*N+M*t ≡ z.val [MOD M] := by simp
  have d : z.val+M*N+M*t ≡ a p [MOD p] := (e.of_dvd l).trans (z.property p w)
  exact Nat.modEq_zero_iff_dvd.mp (((d.mul_left (A i)).add_right (B i)).trans
    (Nat.modEq_zero_iff_dvd.mpr (ha p w i hi hp)))

end
end First.Ordering
