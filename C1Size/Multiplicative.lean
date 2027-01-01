import Compact

namespace First.Tiles
open Finset First.Shell First.Compact

/-- Every positive integer factors uniquely as t*s. -/
def Tile (S : Targets) : Prop :=
  (∀ s ∈ S, 0 < s) ∧ 1 ∈ S ∧ ∃ R : Set ℕ,
    (∀ x : ℕ, 0 < x → ∃ t ∈ R, ∃ s ∈ S, t*s = x) ∧
    (∀ t ∈ R, ∀ s ∈ S, ∀ u ∈ R, ∀ b ∈ S, t*s = u*b → t = u ∧ s = b)

def Smooth (S : Targets) (Y : ℕ) := ∀ s ∈ S, ∀ p : ℕ, p.Prime → p ∣ s → p ≤ Y

def outer (M : ℕ) : Set ℕ :=
  {t | 0 < t ∧ ∀ p, (M.factorization p+1) ∣ t.factorization p}

theorem digit_val {M x : ℕ} (p : ℕ) :
    (∏ q ∈ M.primeFactors, q^(x.factorization q % (M.factorization q+1))).factorization p =
    x.factorization p % (M.factorization p+1) := by
  have pr : Pr M.primeFactors := fun _ hp => Nat.prime_of_mem_primeFactors hp
  rw [primeprod pr]
  split
  · rfl
  next hp =>
    have z : M.factorization p = 0 :=
      Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
    rw [z,zero_add,Nat.mod_one]

theorem residue {M t s : ℕ} (hm : 0 < M) (ht : t ∈ outer M) (ds : s ∣ M) (p : ℕ) :
    (t*s).factorization p % (M.factorization p+1) = s.factorization p := by
  have ps := Nat.pos_of_dvd_of_pos ds hm
  have le : s.factorization p ≤ M.factorization p :=
    (Nat.factorization_le_iff_dvd ps.ne' hm.ne').mpr ds p
  rw [Nat.factorization_mul ht.1.ne' ps.ne',Finsupp.add_apply,Nat.add_mod,
    Nat.mod_eq_zero_of_dvd (ht.2 p),zero_add,Nat.mod_mod,Nat.mod_eq_of_lt (by omega)]

theorem divisor_tile {M : ℕ} (hm : 0 < M) : Tile M.divisors := by
  refine ⟨fun _ hs => Nat.pos_of_mem_divisors hs,Nat.mem_divisors.mpr ⟨one_dvd _,hm.ne'⟩,
    outer M,?_,?_⟩
  · intro x px
    let s := ∏ q ∈ M.primeFactors, q^(x.factorization q % (M.factorization q+1))
    have ps : 0 < s := prod_pos fun q hq => pow_pos (Nat.prime_of_mem_primeFactors hq).pos _
    have d : s ∣ M := by
      apply (Nat.factorization_le_iff_dvd ps.ne' hm.ne').mp
      intro p
      rw [show s.factorization p = _ from digit_val (M:=M) (x:=x) p]
      exact Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))
    have e : s ∣ x := by
      apply (Nat.factorization_le_iff_dvd ps.ne' px.ne').mp
      intro p
      rw [show s.factorization p = _ from digit_val (M:=M) (x:=x) p]
      exact Nat.mod_le _ _
    let t := x / s
    have et : t*s = x := Nat.div_mul_cancel e
    have pt : 0 < t := Nat.div_pos (Nat.le_of_dvd px e) ps
    refine ⟨t,⟨pt,?_⟩,s,Nat.mem_divisors.mpr ⟨d,hm.ne'⟩,et⟩
    intro p
    have v : t.factorization p + s.factorization p = x.factorization p := by
      rw [← Finsupp.add_apply,← Nat.factorization_mul pt.ne' ps.ne',et]
    rw [show s.factorization p = _ from digit_val (M:=M) (x:=x) p] at v
    refine ⟨x.factorization p / (M.factorization p+1),?_⟩
    exact Nat.add_left_cancel ((Nat.add_comm _ _).trans
      (v.trans (Nat.mod_add_div _ _).symm))
  intro t ht s hs u hu b hb e
  have ps := Nat.pos_of_mem_divisors hs
  have pb := Nat.pos_of_mem_divisors hb
  have eq : s = b := by
    apply Nat.eq_of_factorization_eq ps.ne' pb.ne'
    intro p
    rw [← residue hm ht (Nat.mem_divisors.mp hs).1 p,← residue hm hu (Nat.mem_divisors.mp hb).1 p,e]
  subst b
  exact ⟨mul_right_cancel₀ ps.ne' e,rfl⟩

theorem factorial_tile (Y : ℕ) :
    Tile (modulus Y 1).divisors ∧ Smooth (modulus Y 1).divisors Y :=
  ⟨divisor_tile (modpos Y 1),fun _ hs _ hp d => prime_small hp (d.trans (Nat.mem_divisors.mp hs).1)⟩

end First.Tiles
