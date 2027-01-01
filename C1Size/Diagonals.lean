import Widths
namespace First.Grid
open Finset

def tabs (p q T j : ℕ) := (if q^j ≤ T then 1 else 0) + (if p*q^j ≤ T then 1 else 0)

theorem tabs_le (p q T n : ℕ) : ∑ i ∈ range n, tabs p q T i ≤ 2*n := by
  refine (sum_le_card_nsmul _ _ 2 (fun x _ => ?_)).trans (by simp [mul_comm])
  unfold tabs
  split_ifs <;> omega

theorem step_le {p q A k : ℕ} (hp : 1 < p) (pq : p ≤ q) (ka : k < A) (T j : ℕ) :
    tabs p q T (k+j) ≤ min 2 (width p q A T j - k) := by
  have a : p^k*q^j ≤ q^(k+j) := by
    rw [pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left pq k)
  have b : p^(k+1)*q^j ≤ p*q^(k+j) := by
    rw [pow_succ',mul_assoc]
    exact Nat.mul_le_mul_left _ a
  have c := mem_width (by omega : 0 < p) q A T j k
  have d := mem_width (by omega : 0 < p) q A T j (k+1)
  unfold tabs
  split_ifs <;> omega

theorem edge_le {p q A B : ℕ} (hp : 1 < p) (pq : p ≤ q) (ha : 0 < A)
    (ab : A ≤ B) (T : ℕ) :
    tabs p q T A ≤ ∑ j ∈ range (B+1), min 2 (width p q A T j - A) := by
  refine le_trans ?_ (sum_le_sum_of_subset (range_mono (by omega : 2 ≤ B+1)))
  rw [sum_range_succ,sum_range_succ,sum_range_zero,zero_add]
  have a : p^A*q^0 ≤ q^A := by simpa using Nat.pow_le_pow_left pq A
  have b : p^A*q^1 ≤ p*q^A := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    rw [pow_one,pow_succ',pow_succ q,mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left pq n))
  have c := mem_width (by omega : 0 < p) q A T 0 A
  have d := mem_width (by omega : 0 < p) q A T 1 A
  unfold tabs
  split_ifs <;> omega

theorem tabs_lower {p q A : ℕ} (hp : 1 < p) (pq : p ≤ q) (ha : 0 < A) (B T k : ℕ) :
    ∑ j ∈ range (min A B + 1), tabs p q T j ≤ bill (range (B+1)) (width p q A T) k := by
  unfold bill
  by_cases z : min A B < k
  · exact (tabs_le _ _ _ _).trans (by omega)
  by_cases e : k = A
  · subst k
    have ab : A ≤ B := by omega
    rw [min_eq_left ab,sum_range_succ]
    exact Nat.add_le_add (tabs_le _ _ _ _) (edge_le hp pq ha ab T)
  rw [show min A B + 1 = k + (min A B + 1 - k) by omega,sum_range_add]
  exact Nat.add_le_add (tabs_le _ _ _ _) ((sum_le_sum (fun j _ =>
    step_le hp pq (by omega : k < A) T j)).trans
    (sum_le_sum_of_subset (range_mono (by omega))))

theorem tabs_eq {p A : ℕ} (hp : 1 < p) (ha : 0 < A) (q T j : ℕ) :
    tabs p q T j = min 2 (width p q A T j) := by
  have c := mem_width (by omega : 0 < p) q A T j 0
  have d := mem_width (by omega : 0 < p) q A T j 1
  simp only [pow_zero,one_mul,pow_one] at c d
  unfold tabs
  split_ifs <;> omega

theorem prefix_formula {p q A : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p < q)
    (ha : 0 < A) (B T : ℕ) :
    localBill (p^A*q^B) T = ∑ j ∈ range (min A B + 1), tabs p q T j := by
  rw [prefix_correct hp hq pq.ne]
  apply le_antisymm
  swap
  ·
    unfold prefixCost cost
    apply le_inf'
    exact (fun k _ => tabs_lower hp.one_lt pq.le ha B T k)
  rw [← prefix_correct hp hq pq.ne,localBill,grid_divisors hp hq]
  by_cases z : A < B ∧ q^(A+1) ≤ T
  · apply (upper hp.one_lt hq.one_lt _ _ (A+1)).trans
    rw [min_eq_left z.1.le]
    have v : ∑ i ∈ range (B+1), min 2 (width p q A T i - (A+1)) = 0 := by
      refine sum_eq_zero fun i _ => ?_
      have t := mem_width hp.pos q A T i (A+1)
      omega
    rw [bill,v,add_zero]
    have w (j : ℕ) (hj : j ∈ range (A+1)) : tabs p q T j = 2 := by
      have u := mem_range.mp hj
      have a := (Nat.pow_le_pow_right hq.pos u.le).trans z.2
      have b : p*q^j ≤ T := by
        refine (Nat.mul_le_mul pq.le (Nat.pow_le_pow_right hq.pos (by omega : j ≤ A))).trans ?_
        rw [← pow_succ']
        exact z.2
      simp [tabs,a,b]
    rw [sum_congr rfl w]
    simp [mul_comm]
  apply (upper hp.one_lt hq.one_lt _ _ 0).trans
  simp only [bill,mul_zero,zero_add,Nat.sub_zero,← tabs_eq hp.one_lt ha]
  apply le_of_eq
  symm
  apply sum_subset (range_mono (by omega))
  intro i hi hn
  rw [mem_range] at hi hn
  have x : T < q^i := by
    have u : T < q^(A+1) := by omega
    exact lt_of_lt_of_le u (Nat.pow_le_pow_right hq.pos (by omega))
  have y : T < p*q^i := x.trans_le (Nat.le_mul_of_pos_left _ hp.pos)
  simp [tabs,x.not_ge,y.not_ge]

end First.Grid
