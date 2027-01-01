import Sanna

/-! The decomposition underlying the first covering constant.
Every GP meeting three retained integer points is confined to a single
class of valuations at primes above the threshold. -/

namespace ReverseCover
open Progress

def Retained (Y x : ℕ) := 0 < x ∧ ∀ p > Y, Nat.Prime p → ¬p^2 ∣ x
def Same (Y x y : ℕ) := ∀ p > Y, Nat.Prime p → x.factorization p = y.factorization p

variable {u q : ℝ} {a b c i j k Y : ℕ}

theorem relation (x y z : ℝ) (h : i < j) (g : j < k)
    (f1 : u*q^i = x) (f2 : u*q^j = y) (f3 : u*q^k = z) :
    y^((k-j)+(j-i)) = x^(k-j)*z^(j-i) := by
  have e : j*((k-j)+(j-i)) = i*(k-j)+k*(j-i) := by
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le h.le
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le g.le
    rw [Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
    ring
  rw [← f1,← f2,← f3,mul_pow,mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul,e,
    pow_add,pow_add]
  ring

theorem valuation (ha : 0 < a) (hc : 0 < c)
    (h : i < j) (g : j < k)
    (f1 : u*q^i = a) (f2 : u*q^j = b) (f3 : u*q^k = c) (p : ℕ) :
    ((k-j)+(j-i))*b.factorization p =
      (k-j)*a.factorization p+(j-i)*c.factorization p := by
  have e : b^((k-j)+(j-i)) = a^(k-j)*c^(j-i) := by
    exact_mod_cast relation a b c h g f1 f2 f3
  have eq := congrArg (fun m : ℕ => m.factorization p) e
  simp only [Nat.factorization_mul (pow_ne_zero _ ha.ne') (pow_ne_zero _ hc.ne'),
    Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at eq
  exact eq

private theorem two_values {r s x y z : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hx : x < 2) (hy : y < 2) (hz : z < 2) (e : (r+s)*y = r*x+s*z) :
    x = y ∧ y = z := by
  have xx : x = 0 ∨ x = 1 := by omega
  have yy : y = 0 ∨ y = 1 := by omega
  have zz : z = 0 ∨ z = 1 := by omega
  rcases xx with rfl|rfl <;> rcases yy with rfl|rfl <;> rcases zz with rfl|rfl <;>
    simp only [mul_zero,mul_one] at e <;> omega

theorem one_fibre (ha : Retained Y a) (hb : Retained Y b) (hc : Retained Y c)
    (h : i < j) (g : j < k) (f1 : u*q^i = a) (f2 : u*q^j = b) (f3 : u*q^k = c) :
    Same Y a b ∧ Same Y b c ∧ Same Y a c := by
  have bound {t p : ℕ} (s : Retained Y t) (hp : Y < p) (pr : Nat.Prime p) :
      t.factorization p < 2 := lt_of_not_ge fun e =>
    s.2 p hp pr ((pr.pow_dvd_iff_le_factorization s.1.ne').mpr e)
  have f (p : ℕ) (hp : Y < p) (pr : Nat.Prime p) :=
    two_values (Nat.sub_pos_of_lt g) (Nat.sub_pos_of_lt h) (bound ha hp pr)
      (bound hb hp pr) (bound hc hp pr) (valuation ha.1 hc.1 h g f1 f2 f3 p)
  exact ⟨fun p hp pr => (f p hp pr).1,fun p hp pr => (f p hp pr).2,
    fun p hp pr => (f p hp pr).1.trans (f p hp pr).2⟩

theorem any_three (ha : Retained Y a) (hb : Retained Y b) (hc : Retained Y c)
    (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c)
    (fa : (a:ℝ) ∈ GP u q) (fb : (b:ℝ) ∈ GP u q) (fc : (c:ℝ) ∈ GP u q) : Same Y a b := by
  obtain ⟨i,f1⟩ := fa
  obtain ⟨j,f2⟩ := fb
  obtain ⟨k,f3⟩ := fc
  have ij : i ≠ j := by rintro rfl; exact ab (by exact_mod_cast f1.symm.trans f2)
  have jk : j ≠ k := by rintro rfl; exact bc (by exact_mod_cast f2.symm.trans f3)
  have ik : i ≠ k := by rintro rfl; exact ac (by exact_mod_cast f1.symm.trans f3)
  have sy {u v : ℕ} (e : Same Y u v) : Same Y v u := fun p hp h => (e p hp h).symm
  rcases lt_or_gt_of_ne ij with h|h
  · rcases lt_or_gt_of_ne jk with e|e
    · exact (one_fibre ha hb hc h e f1 f2 f3).1
    rcases lt_or_gt_of_ne ik with t|t
    · exact (one_fibre ha hc hb t e f1 f3 f2).2.2
    · exact (one_fibre hc ha hb t h f3 f1 f2).2.1
  · rcases lt_or_gt_of_ne ik with e|e
    · exact sy (one_fibre hb ha hc h e f2 f1 f3).1
    rcases lt_or_gt_of_ne jk with t|t
    · exact sy (one_fibre hb hc ha t e f2 f3 f1).2.2
    · exact sy (one_fibre hc hb ha t h f3 f2 f1).2.1

theorem confined (S : Finset ℕ) (ret : ∀ a ∈ S, Retained Y a)
    (on : ∀ a ∈ S, (a:ℝ) ∈ GP u q) (sz : 2 < S.card) : ∀ a ∈ S, ∀ b ∈ S, Same Y a b := by
  intro a ha b hb
  by_cases e : a = b
  · subst b; exact fun _ _ _ => rfl
  have ns : ¬ S ⊆ {a,b} := fun h => sz.not_ge ((Finset.card_le_card h).trans Finset.card_le_two)
  obtain ⟨c,hc,k⟩ := Finset.not_subset.mp ns
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at k
  exact any_three (ret _ ha) (ret _ hb) (ret _ hc) e (Ne.symm k.2) (Ne.symm k.1) (on _ ha) (on _ hb) (on _ hc)

end ReverseCover
