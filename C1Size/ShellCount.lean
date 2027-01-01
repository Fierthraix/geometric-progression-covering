import ShellRigidity
namespace First.Shell
open Finset
noncomputable section
open scoped Classical

def mass (D : Targets) : ℝ := ∑ p ∈ D, 1/(p:ℝ)
def squares (D : Targets) : ℝ := ∑ p ∈ D, 1/(p:ℝ)^2
def deep (D : Targets) (k n : ℕ) :=
  (Icc 1 n).filter fun x => k ≤ degree D x
def omitted (D : Targets) (h n : ℕ) :=
  (Icc 1 n).filter fun x => ¬ok D h x

theorem mass_nonneg (D : Targets) : 0 ≤ mass D := sum_nonneg fun _ _ => by positivity
theorem squares_nonneg (D : Targets) : 0 ≤ squares D := sum_nonneg fun _ _ => by positivity

variable {D : Targets} {p x : ℕ}

theorem degree_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    degree D (a*b) = degree D a + degree D b := by
  simp only [degree,Nat.factorization_mul ha.ne' hb.ne',Finsupp.add_apply,sum_add_distrib]

theorem degree_prime (hp : p.Prime) (h : p ∈ D) : degree D p = 1 := by
  unfold degree
  rw [sum_eq_single_of_mem p h,hp.factorization_self]
  intro i _ ne
  simp [hp.factorization,ne]

theorem extract {d k n : ℕ} (hp : p.Prime) (h : p ∈ D)
    (hx : x ∈ Icc 1 n) (high : k+d ≤ degree D x) (dv : p^d ∣ x) :
    x ∈ (deep D k (n/p^d)).image (p^d * ·) := by
  obtain ⟨a,b⟩ := mem_Icc.mp hx
  have pos := Nat.div_pos (Nat.le_of_dvd a dv) (pow_pos hp.pos d)
  have wd : degree D (p^d) = d := by
    simp only [degree,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,← mul_sum]
    rw [← degree,degree_prime hp h,mul_one]
  have eq := degree_mul (D:=D) (pow_pos hp.pos d) pos
  rw [Nat.mul_div_cancel' dv,wd] at eq
  exact mem_image.mpr ⟨x/p^d,mem_filter.mpr ⟨mem_Icc.mpr ⟨pos,Nat.div_le_div_right b⟩,
    by omega⟩,Nat.mul_div_cancel' dv⟩

theorem deep_bound (pr : ∀ p ∈ D, Nat.Prime p) (k n : ℕ) :
    ((deep D k n).card:ℝ) ≤ n * mass D ^ k := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero,mul_one]
    exact_mod_cast (show (deep D 0 n).card ≤ n from
      (card_filter_le _ _).trans (by simp [Nat.card_Icc]))
  | succ k ih =>
    let f := fun p : ℕ => (deep D k (n/p^1)).image (p^1 * ·)
    have h : deep D (k+1) n ⊆ D.biUnion f := by
      intro x h
      obtain ⟨hx,hk⟩ := mem_filter.mp h
      obtain ⟨p,hp,t⟩ := exists_ne_zero_of_sum_ne_zero
        (show (∑ p ∈ D, x.factorization p) ≠ 0 from (show degree D x ≠ 0 by omega))
      have dv : p ∣ x := by
        by_contra u
        exact t (Nat.factorization_eq_zero_of_not_dvd u)
      exact mem_biUnion.mpr ⟨p,hp,extract (pr p hp) (d:=1) hp hx hk
        (by simpa using dv)⟩
    have a := (card_le_card h).trans card_biUnion_le
    apply le_trans (Nat.cast_le.mpr a)
    rw [Nat.cast_sum,pow_succ,← mul_assoc]
    conv_rhs => rhs; unfold mass
    rw [mul_sum]
    apply sum_le_sum
    intro p _
    have m := pow_nonneg (mass_nonneg D) k
    refine (Nat.cast_le.mpr (card_image_le (s:=deep D k (n/p^1)) (f:=(p^1 * ·)))).trans
      ((ih _).trans ?_)
    rw [pow_one]
    exact (mul_le_mul_of_nonneg_right Nat.cast_div_le m).trans_eq (by ring)

theorem omitted_bound (pr : ∀ p ∈ D, Nat.Prime p) (k n : ℕ) :
    ((omitted D (k+1) n).card:ℝ) ≤ n * mass D ^ k * squares D := by
  let f := fun p : ℕ => (deep D k (n/p^2)).image (p^2 * ·)
  have h : omitted D (k+1) n ⊆ D.biUnion f := by
    intro x h
    obtain ⟨hx,hk⟩ := mem_filter.mp h
    have px : 0 < x := (mem_Icc.mp hx).1
    unfold ok at hk
    push Not at hk
    obtain ⟨j,p,hp,t⟩ := hk px
    exact mem_biUnion.mpr ⟨p,hp,extract (pr p hp) (d:=2) hp hx
      (by omega) (((pr p hp).pow_dvd_iff_le_factorization px.ne').mpr t)⟩
  have a := (card_le_card h).trans card_biUnion_le
  apply le_trans (Nat.cast_le.mpr a)
  rw [Nat.cast_sum,squares,mul_sum]
  apply sum_le_sum
  intro p _
  refine (Nat.cast_le.mpr (card_image_le (s:=deep D k (n/p^2)) (f:=(p^2 * ·)))).trans
    ((deep_bound pr k _).trans ?_)
  exact (mul_le_mul_of_nonneg_right Nat.cast_div_le
    (pow_nonneg (mass_nonneg D) k)).trans_eq (by rw [Nat.cast_pow]; ring)
end
end First.Shell
