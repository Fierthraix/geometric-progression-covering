import SuppMass
namespace First.Tiles
open Finset First.Compact ReverseCover

def pool (p q : ℕ) := (p^2*q^2).divisors
def unused (S : Targets) (p : ℕ) := ∀ s ∈ S, ¬p ∣ s
def wt (p : ℕ) : ℚ := 1/(p:ℚ)^2

theorem wt_mono {p q : ℕ} (hp : 0 < p) (e : p ≤ q) : wt q ≤ wt p := by
  unfold wt
  gcongr

theorem pool_tile {p q : ℕ} (hp : p.Prime) (hq : q.Prime) : Tile (pool p q) :=
  divisor_tile (Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _))

theorem pool_size {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (l : p < q) :
    1 ≤ recip (pool p q) ∧ recip (pool p q) ≤ 9 := by
  have t := pool_tile hp hq
  have e : (pool p q).card = 9 := by
    have c : (p^2).Coprime (q^2) := (((Nat.coprime_primes hp hq).mpr l.ne).pow_left _).pow_right _
    rw [pool,c.card_divisors_mul,Nat.divisors_prime_pow hp,Nat.divisors_prime_pow hq]
    simp
  constructor
  · simpa only [Nat.cast_one,div_one,recip] using (single_le_sum (f:=fun x : ℕ => 1/(x:ℚ)) (fun i _ => by positivity) t.2.1)
  unfold recip
  refine (sum_le_sum (g:=fun _ => (1:ℚ)) ?_).trans (by simp [e])
  intro i hi
  have v : (1:ℚ) ≤ i := by exact_mod_cast (show 1 ≤ i from t.1 _ hi)
  exact (one_div_le_one_div_of_le (by norm_num : (0:ℚ) < 1) v).trans_eq (by norm_num)

theorem pool_away {p q : ℕ} {S : Targets} (hp : p.Prime) (hq : q.Prime)
    (a : unused S p) (b : unused S q) :
    ∀ d ∈ pool p q, ∀ s ∈ S, d.Coprime s := by
  intro d hd s hs
  have i := hp.coprime_iff_not_dvd.mpr (a s hs)
  have j := hq.coprime_iff_not_dvd.mpr (b s hs)
  exact Nat.Coprime.of_dvd_left (Nat.mem_divisors.mp hd).1 ((i.pow_left _).mul_left (j.pow_left _))

theorem remains {p q r : ℕ} {S : Targets} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (np : r ≠ p) (nq : r ≠ q) (m : unused S r) :
    unused (blocks (pool p q) S) r := by
  intro x hx
  obtain ⟨⟨d,s⟩,h,rfl⟩ := mem_image.mp hx
  obtain ⟨hd,hs⟩ := mem_product.mp h
  intro v
  have g := (hr.dvd_mul.mp v).resolve_right (m s hs)
  rcases hr.dvd_mul.mp (g.trans (Nat.mem_divisors.mp hd).1) with e|e
  · exact np ((Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow e))
  · exact nq ((Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow e))

theorem price_discount {D S : Targets} (t : Tile S) (u : Tile D)
    (co : ∀ d ∈ D, ∀ s ∈ S, d.Coprime s) {A : Targets} (a : A ⊆ D)
    {b : ℕ} (hb : b ∈ D) (m : ∀ d ∈ A, b ≤ d)
    (plan : ∀ x ∈ S, F (A.image (· * x)) ≤ 2) :
    recip A * price S - 1/b ≤ recip D * (price S - price (blocks D S)) := by
  have g := mass_packets t.1 u.1 hb m plan
  have p := recip_pos t
  have q := recip_pos u
  have z : recip (D \ A) + recip A = recip D := sum_sdiff a
  have h : recip D * price (blocks D S) ≤ recip (D \ A)*price S + 1/b := by
    rw [price,price,blocks_recip u.1 co]
    have k := u.1 _ hb
    field_simp at g ⊢
    linarith
  rw [mul_sub,← z]
  rw [← z] at h
  linarith

theorem price_lower {S : Targets} (t : Tile S) : (34:ℚ)/100 ≤ price S := by
  have e := strict t
  rw [Source.all_values] at e
  change C₁ < (price S:ℝ) at e
  have h := strong_lower.trans e
  by_contra! z
  have w : (price S:ℝ) < 34/100 := by simpa using (Rat.cast_lt (K:=ℝ)).mpr z
  linarith

end First.Tiles
