import Sharp
namespace First.Shell
open Finset ReverseCover Progress

def degree (D : Targets) (x : ℕ) := ∑ p ∈ D, x.factorization p
def partD (D : Targets) (x : ℕ) := ∏ p ∈ D, p^(x.factorization p)
def key (D : Targets) (h x : ℕ) := if degree D x ≤ h then 0 else partD D x
def ok (D : Targets) (h x : ℕ) := 0 < x ∧
  (h < degree D x → ∀ p ∈ D, x.factorization p < 2)

variable {D : Targets} {h a b c r s : ℕ}

theorem scale_degree (e : ∀ p ∈ D,
    (r+s)*b.factorization p = r*a.factorization p + s*c.factorization p) :
    (r+s)*degree D b = r*degree D a + s*degree D c := by
  simp only [degree,mul_sum,← sum_add_distrib]
  exact sum_congr rfl e

theorem edge (hr : 0 < r) (hs : 0 < s) (ra : ok D h a) (high : h < degree D a)
    (e : ∀ p ∈ D, (r+s)*b.factorization p = r*a.factorization p + s*c.factorization p)
    (l : degree D c ≤ degree D a) :
    key D h a = key D h b ∧ key D h b = key D h c := by
  have f (p) (hp : p ∈ D) : a.factorization p ≤ b.factorization p := by
    have m := ra.2 high p hp
    by_contra! t
    have z : b.factorization p = 0 := by omega
    have v := e p hp
    rw [z,mul_zero] at v
    have := Nat.mul_pos hr (by omega : 0 < a.factorization p)
    omega
  have da : degree D a ≤ degree D b := sum_le_sum f
  have db : degree D b ≤ degree D a := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < r+s by omega)
    rw [scale_degree e,add_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ l) _
  have u := (sum_eq_sum_iff_of_le f).mp (le_antisymm da db)
  have v (p) (hp : p ∈ D) : b.factorization p = c.factorization p := by
    have t := e p hp
    rw [add_mul,u p hp] at t
    exact mul_left_cancel₀ hs.ne' (Nat.add_left_cancel t)
  have eq {x y : ℕ} (g : ∀ p ∈ D, x.factorization p = y.factorization p) :
      key D h x = key D h y := by
    have e1 : degree D x = degree D y := sum_congr rfl g
    have e2 : partD D x = partD D y :=
      prod_congr rfl fun p hp => by rw [g p hp]
    rw [key,key,e1,e2]
  exact ⟨eq u,eq v⟩

theorem convex (hr : 0 < r) (hs : 0 < s) (ra : ok D h a) (rc : ok D h c)
    (e : ∀ p ∈ D, (r+s)*b.factorization p = r*a.factorization p + s*c.factorization p) :
    key D h a = key D h b ∧ key D h b = key D h c ∧ key D h a = key D h c := by
  suffices key D h a = key D h b ∧ key D h b = key D h c from
    ⟨this.1,this.2,this.1.trans this.2⟩
  by_cases small : degree D a ≤ h ∧ degree D c ≤ h
  · have m : degree D b ≤ h := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < r+s by omega)
      rw [scale_degree e,add_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ small.1) (Nat.mul_le_mul_left _ small.2)
    simp [key,small.1,small.2,m]
  rcases le_total (degree D c) (degree D a) with l|l
  · exact edge hr hs ra (by omega) e l
  · have t := edge hs hr rc (b:=b) (by omega)
      (fun p hp => by rw [add_comm s r,e p hp,add_comm (r*_)] ) l
    exact ⟨t.2.symm,t.1.symm⟩

variable {u q : ℝ} {i j k : ℕ}

theorem ordered (ha : ok D h a) (hc : ok D h c)
    (ij : i < j) (jk : j < k) (f1 : u*q^i = a) (f2 : u*q^j = b) (f3 : u*q^k = c) :
    key D h a = key D h b ∧ key D h b = key D h c ∧ key D h a = key D h c :=
  convex (Nat.sub_pos_of_lt jk) (Nat.sub_pos_of_lt ij) ha hc
    (fun p _ => valuation ha.1 hc.1 ij jk f1 f2 f3 p)

theorem three (ha : ok D h a) (hb : ok D h b) (hc : ok D h c)
    (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c)
    (fa : (a:ℝ) ∈ GP u q) (fb : (b:ℝ) ∈ GP u q) (fc : (c:ℝ) ∈ GP u q) :
    key D h a = key D h b := by
  obtain ⟨i,f1⟩ := fa
  obtain ⟨j,f2⟩ := fb
  obtain ⟨k,f3⟩ := fc
  have ij : i ≠ j := by rintro rfl; exact ab (by exact_mod_cast f1.symm.trans f2)
  have jk : j ≠ k := by rintro rfl; exact bc (by exact_mod_cast f2.symm.trans f3)
  have ik : i ≠ k := by rintro rfl; exact ac (by exact_mod_cast f1.symm.trans f3)
  rcases lt_or_gt_of_ne ij with l|l
  · rcases lt_or_gt_of_ne jk with e|e
    · exact (ordered ha hc l e f1 f2 f3).1
    rcases lt_or_gt_of_ne ik with t|t
    · exact (ordered ha hb t e f1 f3 f2).2.2
    · exact (ordered hc hb t l f3 f1 f2).2.1
  · rcases lt_or_gt_of_ne ik with e|e
    · exact (ordered hb hc l e f2 f1 f3).1.symm
    rcases lt_or_gt_of_ne jk with t|t
    · exact (ordered hb ha t e f2 f3 f1).2.2.symm
    · exact (ordered hc ha t l f3 f2 f1).2.1.symm

theorem rigid (S : Targets) (ret : ∀ a ∈ S, ok D h a)
    (onS : On S u q) (sz : 2 < S.card) : ∀ a ∈ S, ∀ b ∈ S, key D h a = key D h b := by
  intro x hx y hy
  by_cases e : x = y
  · rw [e]
  have ns : ¬ S ⊆ {x,y} := fun g => sz.not_ge ((card_le_card g).trans card_le_two)
  obtain ⟨z,hz,l⟩ := not_subset.mp ns
  simp only [mem_insert,mem_singleton,not_or] at l
  exact three (ret _ hx) (ret _ hy) (ret _ hz) e (Ne.symm l.2) (Ne.symm l.1)
    (onS _ hx) (onS _ hy) (onS _ hz)

end First.Shell

