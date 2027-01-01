import Diagonals
namespace First.Grid
open Finset

theorem tabs_diff (p q T j : ℕ) (h : 0 < T) :
    (tabs p q T j:ℚ) - (tabs p q (T-1) j:ℚ) =
    (if T = q^j then 1 else 0) + (if T = p*q^j then 1 else 0) := by
  have aux (d : ℕ) : (if d ≤ T then (1:ℚ) else 0) -
      (if d ≤ T-1 then 1 else 0) = if T = d then 1 else 0 := by
    split_ifs <;> first | omega | norm_num
  simp only [tabs,Nat.cast_add,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  rw [add_sub_add_comm,aux,aux]

theorem jump_identity {p q A : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p < q)
    (ha : 0 < A) (B T : ℕ) (h : 0 < T) :
    (jump (p^A*q^B) (T-1):ℚ) =
      ∑ j ∈ range (min A B + 1),
        ((if T = q^j then 1 else 0) + (if T = p*q^j then 1 else 0) : ℚ) := by
  rw [jump,Nat.cast_sub (bill_mono _ (Nat.le_succ _)),Nat.succ_eq_add_one,Nat.sub_add_cancel h,
    prefix_formula hp hq pq ha,prefix_formula hp hq pq ha,Nat.cast_sum,Nat.cast_sum,
    ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => tabs_diff _ _ _ _ h

theorem reciprocal {M d : ℕ} (hd : d ∈ M.divisors) :
    (∑ s ∈ M.divisors, (if s = d then (1:ℚ) else 0)/s) = 1/(d:ℚ) := by
  simp only [ite_div,zero_div]
  rw [sum_ite_eq',ite_eq_left hd]

theorem divisor_formula {p q A : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p < q)
    (ha : 0 < A) (B : ℕ) :
    divisorValue (p^A*q^B) =
      ((p^A*q^B).totient:ℚ)/(2*((p:ℚ)^A*q^B)) *
        (1+1/(p:ℚ)) * ∑ j ∈ range (min A B + 1), ((q:ℚ)⁻¹)^j := by
  let M := p^A*q^B
  have hm : M ≠ 0 := mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero)
  have s : (∑ t ∈ M.divisors, (jump M (t-1):ℚ)/t) =
      (1+1/(p:ℚ)) * ∑ j ∈ range (min A B + 1), ((q:ℚ)⁻¹)^j := by
    calc
      _ = ∑ t ∈ M.divisors, ∑ j ∈ range (min A B + 1),
          ((if t = q^j then (1:ℚ) else 0)/t + (if t = p*q^j then (1:ℚ) else 0)/t) := by
        apply sum_congr rfl
        intro t ht
        rw [jump_identity hp hq pq ha _ _ (Nat.pos_of_mem_divisors ht),sum_div]
        simp only [add_div]
      _ = _ := by
        rw [sum_comm,mul_sum]
        apply sum_congr rfl
        intro j hj
        have := mem_range.mp hj
        have d := Nat.pow_dvd_pow q (by omega : j ≤ B)
        have e : q^j ∈ M.divisors := Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_right d _,hm⟩
        have f : p*q^j ∈ M.divisors := Nat.mem_divisors.mpr
          ⟨mul_dvd_mul (dvd_pow_self _ ha.ne') d,hm⟩
        rw [sum_add_distrib,reciprocal e,reciprocal f,Nat.cast_mul,Nat.cast_pow,inv_pow]
        simp only [div_eq_mul_inv,mul_inv]
        ring
  rw [divisorValue,s,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,mul_assoc]

theorem totient_ratio {p A : ℕ} (hp : p.Prime) (ha : 0 < A) :
    ((p^A).totient:ℚ) = (p:ℚ)^A * (1 - (p:ℚ)⁻¹) := by
  rw [Nat.totient_prime_pow hp ha,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub hp.one_lt.le,Nat.cast_one]
  have nz : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  rw [Nat.succ_sub_one,pow_succ]
  field_simp

/-- The entire two-prime approximation requires only one exponent minimum. -/
theorem closed {p q A B : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p < q)
    (ha : 0 < A) (hb : 0 < B) :
    divisorValue (p^A*q^B) =
    (1-1/(p:ℚ)^2) * (1-1/(q:ℚ)^(min A B + 1)) / 2 := by
  have co := (Nat.coprime_primes hp hq).mpr pq.ne
  have p0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have q0 : (q:ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have geom : (1-(q:ℚ)⁻¹) * ∑ j ∈ range (min A B + 1), ((q:ℚ)⁻¹)^j =
      1-1/(q:ℚ)^(min A B + 1) := by
    rw [← neg_sub,neg_mul,mul_geom_sum,inv_pow,one_div,neg_sub]
  rw [divisor_formula hp hq pq ha,Nat.totient_mul ((co.pow_left A).pow_right B),
    Nat.cast_mul,totient_ratio hp ha,totient_ratio hq hb,← geom]
  field_simp
  ring

theorem check_two : approxC 2 = 3/8 := by
  rw [compressed,show modulus 2 1 = 2^4 * 3^0 by decide,
    divisor_formula Nat.prime_two Nat.prime_three (by decide) (by decide)]
  norm_num
  rw [show Nat.totient 16 = 8 by decide]
  norm_num

theorem check_three : approxC 3 = 1093/2916 := by
  rw [compressed,show modulus 3 1 = 2^6 * 3^6 by decide,
    closed Nat.prime_two Nat.prime_three (by decide) (by decide) (by decide)]
  norm_num

end First.Grid
