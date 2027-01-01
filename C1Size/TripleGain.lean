import SafeStrips
namespace First.Pairs
open Finset ReverseCover
noncomputable section

def triple (Y n p q : ℕ) :=
  (strip Y n (p^2) ∪ strip Y n (p*q)) ∪ strip Y n (q^2)

variable {Y n p q : ℕ}

theorem triple_sub (hp : p ∈ band Y) (hq : q ∈ band Y) :
    triple Y n p q ⊆ rough (modulus Y 1) n := by
  obtain ⟨_,_,a,b⟩ := data hp
  obtain ⟨_,_,c,d⟩ := data hq
  exact union_subset (union_subset (strip_sub (pow_pos a.pos _) (b.pow_left _) _)
    (strip_sub (mul_pos a.pos c.pos) (b.mul_left d) _))
    (strip_sub (pow_pos c.pos _) (d.pow_left _) _)

theorem primes_triple (hp : p ∈ band Y) (hq : q ∈ band Y) {t r : ℕ}
    (h : t ∈ triple Y n p q) (hr : r ∈ band Y) (dv : r ∣ t) : r = p ∨ r = q := by
  have pr := (data hr).2.2.1
  rw [← Nat.prime_dvd_prime_iff_eq pr (data hp).2.2.1,
      ← Nat.prime_dvd_prime_iff_eq pr (data hq).2.2.1]
  simp only [triple,mem_union] at h
  rcases h with (a|a)|a
  · exact Or.inl (pr.dvd_of_dvd_pow (confined_prime a hr dv))
  · exact pr.dvd_mul.mp (confined_prime a hr dv)
  · exact Or.inr (pr.dvd_of_dvd_pow (confined_prime a hr dv))

theorem some_prime {t : ℕ} (h : t ∈ triple Y n p q) : p ∣ t ∨ q ∣ t := by
  simp only [triple,mem_union] at h
  rcases h with (a|a)|a
  · exact Or.inl ((dvd_pow_self p (by decide : 2 ≠ 0)).trans (member_dvd a))
  · exact Or.inl ((dvd_mul_right _ _).trans (member_dvd a))
  · exact Or.inr ((dvd_pow_self q (by decide : 2 ≠ 0)).trans (member_dvd a))

theorem triple_fee (hp : p ∈ band Y) (hq : q ∈ band Y) (ne : p ≠ q) :
    fee Y n (triple Y n p q) = fee Y n (strip Y n (p^2)) +
      fee Y n (strip Y n (p*q)) + fee Y n (strip Y n (q^2)) := by
  have a := (data hp).2.2.1
  have b := (data hq).2.2.1
  have f {t : ℕ} (ht : t ∈ strip Y n (p^2)) (h : q ∣ t) : False :=
    ne.symm ((Nat.prime_dvd_prime_iff_eq b a).mp (b.dvd_of_dvd_pow (confined_prime ht hq h)))
  have g {t : ℕ} (ht : t ∈ strip Y n (q^2)) (h : p ∣ t) : False :=
    ne ((Nat.prime_dvd_prime_iff_eq a b).mp (a.dvd_of_dvd_pow (confined_prime ht hp h)))
  have d1 : Disjoint (strip Y n (p^2)) (strip Y n (p*q)) :=
    disjoint_left.mpr fun _ ht h => f ht ((dvd_mul_left _ _).trans (member_dvd h))
  have d2 : Disjoint (strip Y n (p^2)) (strip Y n (q^2)) :=
    disjoint_left.mpr fun _ ht h => f ht ((dvd_pow_self q (by decide : 2 ≠ 0)).trans (member_dvd h))
  have d3 : Disjoint (strip Y n (p*q)) (strip Y n (q^2)) :=
    disjoint_left.mpr fun _ ht h => g h ((dvd_mul_right _ _).trans (member_dvd ht))
  unfold fee triple
  rw [sum_union (disjoint_union_left.mpr ⟨d2,d3⟩),sum_union d1]

theorem packet_cover (a : 0 < p) (l : p < q) :
    group Y n (triple Y n p q) ⊆ (Icc 1 (n/p^2)).biUnion (OddCover.packet (p^2) (p*q) (q^2)) := by
  intro x hx
  obtain ⟨t,ht,fx⟩ := mem_biUnion.mp hx
  obtain ⟨s,e⟩ := mem_filter.mp fx
  obtain ⟨u,v⟩ := mem_Icc.mp (mem_filter.mp s).1
  have dx : t ∣ x := by
    rw [← e]
    exact (dvd_mul_right _ _).trans (dvd_of_eq (decomp (modulus Y 1) x))
  have aux {d : ℕ} (h : t ∈ strip Y n d) (hd : p^2 ≤ d) :
      x/d ∈ Icc 1 (n/p^2) ∧ d*(x/d) = x := by
    have dv := (member_dvd h).trans dx
    exact ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd u dv) (Nat.pos_of_dvd_of_pos dv u),
      (Nat.div_le_div_right v).trans (Nat.div_le_div_left hd (pow_pos a 2))⟩,Nat.mul_div_cancel' dv⟩
  simp only [triple,mem_union] at ht
  apply mem_biUnion.mpr
  rcases ht with (h|h)|h
  · obtain ⟨b,c⟩ := aux h le_rfl
    exact ⟨_,b,by simp [OddCover.packet,c]⟩
  · obtain ⟨b,c⟩ := aux h (by rw [sq]; exact Nat.mul_le_mul_left _ l.le)
    exact ⟨_,b,by simp [OddCover.packet,c]⟩
  · obtain ⟨b,c⟩ := aux h (Nat.pow_le_pow_left l.le 2)
    exact ⟨_,b,by simp [OddCover.packet,c]⟩

theorem triple_cost (hp : 0 < p) (l : p < q) :
    F (group Y n (triple Y n p q)) ≤ 2*(n/p^2) := by
  refine (mono (packet_cover hp l)).trans ((multi _ _).trans ?_)
  have a : p^2 < p*q := by rw [sq]; exact Nat.mul_lt_mul_of_pos_left l hp
  refine (sum_le_sum (fun x hx => OddCover.packet_line (pow_pos hp 2) a
    (by ring : p*q*(p*q) = p^2*q^2) x (mem_Icc.mp hx).1)).trans ?_
  simp [Nat.card_Icc,mul_comm]

def Ready (Y n : ℕ) := 100*(band Y).card ≤ Y ∧
    ∀ d, 0 < d → d ≤ (4*Y)^2 → 68*(n/d) ≤ 100*model (modulus Y 1) (n/d)

theorem triple_gain (hy : 0 < Y) (g : Ready Y n)
    (hp : p ∈ band Y) (hq : q ∈ band Y) (l : p < q) :
    200 * F (group Y n (triple Y n p q)) + 2*(n/(4*Y)^2) + 400*(n/q^2) ≤
      200 * fee Y n (triple Y n p q) + 400*(n/p^2) := by
  have a := (data hp).2.2.1.pos
  have b := (data hq).2.2.1.pos
  have r := Nat.pow_le_pow_left (data hq).2.1 2
  have e (d) (hd : 0 < d) (w : d ≤ q^2) :
      67*(n/q^2) ≤ 100*fee Y n (strip Y n d) :=
    (Nat.mul_le_mul_left _ (Nat.div_le_div_left w hd)).trans
      (strip_fee hy hd g.1 (g.2 d hd (w.trans r)))
  have i := e (p^2) (pow_pos a _) (Nat.pow_le_pow_left l.le 2)
  have j := e (p*q) (mul_pos a b) (by rw [sq]; exact Nat.mul_le_mul_right _ l.le)
  have k := e (q^2) (pow_pos b _) le_rfl
  have v := Nat.div_le_div_left (a:=n) r (pow_pos b 2)
  have t := triple_cost (Y:=Y) (n:=n) a l
  rw [triple_fee hp hq l.ne]
  omega

end
end First.Pairs

