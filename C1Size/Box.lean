import ShellEval

namespace First.Compact
open Finset First.Shell

def Pr (P : Targets) := ∀ p ∈ P, Nat.Prime p

def Supported (P : Targets) (x : ℕ) := ∀ p ∉ P, x.factorization p = 0

theorem smallPr (Y : ℕ) : Pr Y.primesLE := fun _ h => (Nat.mem_primesLE.mp h).2
theorem shellPr (Y Z : ℕ) : Pr (between Y Z) := fun p hp => (between_pr Y Z p hp).1

theorem apart {Y Z p : ℕ} (u : p ∈ Y.primesLE) (v : p ∈ between Y Z) : False :=
  (mem_Ioc.mp (mem_filter.mp v).1).1.not_ge (Nat.mem_primesLE.mp u).1

theorem primeprod {P : Targets} (pr : Pr P) (f : ℕ → ℕ) (p : ℕ) :
    (∏ q ∈ P, q^(f q)).factorization p = if p ∈ P then f p else 0 := by
  rw [Nat.factorization_prod (fun q hq => pow_ne_zero _ (pr q hq).ne_zero),
    Finsupp.finsetSum_apply]
  have away (q) (hq : q ∈ P) (ne : q ≠ p) : (q ^ f q).factorization p = 0 := by
    simp [Nat.factorization_pow,(pr q hq).factorization,ne.symm]
  by_cases m : p ∈ P
  · rw [ite_eq_left m,sum_eq_single_of_mem p m away,Nat.factorization_pow,
      Finsupp.smul_apply,(pr p m).factorization_self,smul_eq_mul,mul_one]
  rw [ite_eq_right m]
  exact sum_eq_zero (fun q hq => away q hq (by rintro rfl; contradiction))

theorem part_pos {P : Targets} (pr : Pr P) (x : ℕ) : 0 < partD P x :=
  prod_pos fun q hq => pow_pos (pr q hq).pos _

theorem part_val {P : Targets} (pr : Pr P) (x p : ℕ) :
    (partD P x).factorization p = if p ∈ P then x.factorization p else 0 :=
  primeprod pr _ _

theorem part_sup {P : Targets} (pr : Pr P) (x : ℕ) : Supported P (partD P x) := by
  intro p hp
  rw [part_val pr,ite_eq_right hp]

theorem part_eq {P : Targets} (pr : Pr P) {x : ℕ} (px : 0 < x) (s : Supported P x) :
    partD P x = x := by
  apply Nat.eq_of_factorization_eq (part_pos pr x).ne' px.ne'
  intro p
  rw [part_val pr]
  split
  · rfl
  · exact (s _ ‹_›).symm

theorem part_le {P : Targets} (pr : Pr P) {x : ℕ} (px : 0 < x) : partD P x ∣ x := by
  apply (Nat.factorization_le_iff_dvd (part_pos pr x).ne' px.ne').mp
  intro p
  rw [part_val pr]
  split <;> simp

theorem bd_iff {x : ℕ} (px : 0 < x) (Y a : ℕ) :
    bounded Y a x ↔ ∀ p ∈ Y.primesLE, x.factorization p < a := by
  constructor
  · intro bd p hp
    obtain ⟨l,r⟩ := Nat.mem_primesLE.mp hp
    exact lt_of_not_ge fun h =>
      bd p (mem_Icc.mpr ⟨r.two_le,l⟩) ((r.pow_dvd_iff_le_factorization px.ne').mpr h)
  intro all i hi dv
  obtain ⟨l,r⟩ := mem_Icc.mp hi
  obtain ⟨p,pr,pd⟩ := Nat.exists_prime_and_dvd (show i ≠ 1 by omega)
  apply (all p (Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd (by omega) pd).trans r,pr⟩)).not_ge
  exact (pr.pow_dvd_iff_le_factorization px.ne').mp ((pow_dvd_pow_of_dvd pd a).trans dv)

def box (P : Targets) (a : ℕ) : Targets :=
  (Fintype.piFinset (fun _ : ↥P => range a)).image fun f => ∏ p ∈ P.attach, p.val^(f p)

theorem box_mem {P : Targets} (pr : Pr P) {x a : ℕ} :
    x ∈ box P a ↔ 0 < x ∧ Supported P x ∧ ∀ p ∈ P, x.factorization p < a := by
  constructor
  · intro h
    obtain ⟨f,m,rfl⟩ := mem_image.mp h
    let g := fun p => if hp : p ∈ P then f ⟨p,hp⟩ else 0
    have e : (∏ p ∈ P.attach,p.val^(f p)) = ∏ p ∈ P,p^(g p) := by
      rw [← prod_attach P (fun p => p^(g p))]
      exact prod_congr rfl fun p _ => by simp [g,p.property]
    rw [e]
    refine ⟨prod_pos (fun q hq => pow_pos (pr q hq).pos _),?_,?_⟩
    · intro p hp
      rw [primeprod pr,ite_eq_right hp]
    intro p hp
    rw [primeprod pr,ite_eq_left hp,show g p = f ⟨p,hp⟩ by simp [g,hp]]
    exact mem_range.mp (Fintype.mem_piFinset.mp m ⟨p,hp⟩)
  rintro ⟨px,s,bd⟩
  refine mem_image.mpr ⟨fun p => x.factorization p.val,
    Fintype.mem_piFinset.mpr (fun p => mem_range.mpr (bd _ p.property)),?_⟩
  exact (prod_attach P (fun p => p^(x.factorization p))).trans (part_eq pr px s)

end First.Compact
