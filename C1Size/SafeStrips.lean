import Evaluator
namespace First.Pairs
open Finset ReverseCover
noncomputable section
open scoped Classical

def band (Y : ℕ) := between Y (4*Y)
def safe (Y m : ℕ) := (rough (modulus Y 1) m).filter fun u => ∀ p ∈ band Y, ¬p ∣ u
def strip (Y n d : ℕ) := (safe Y (n/d)).image (d * ·)
def fee (Y n : ℕ) (I : Targets) := ∑ t ∈ I, localBill (modulus Y 1) (n/t)
def group (Y n : ℕ) (I : Targets) :=
  I.biUnion fun t => fibre (part (modulus Y 1)) t (represented (modulus Y 1) n)

theorem data {Y p : ℕ} (h : p ∈ band Y) :
    Y < p ∧ p ≤ 4*Y ∧ p.Prime ∧ p.Coprime (modulus Y 1) := by
  obtain ⟨a,b⟩ := mem_Ioc.mp (mem_filter.mp h).1
  exact ⟨a,b,between_pr _ _ p h⟩

theorem fee_card {Y n : ℕ} {I : Targets} (h : I ⊆ rough (modulus Y 1) n) :
    fee Y n I ≤ (group Y n I).card := by
  let M := modulus Y 1
  let f (t : ℕ) := fibre (part M) t (represented M n)
  have dis : (I : Set ℕ).PairwiseDisjoint f := by
    intro i _ j _ ne
    exact disjoint_left.mpr fun _ u v => ne ((mem_filter.mp u).2.symm.trans (mem_filter.mp v).2)
  change _ ≤ (I.biUnion f).card
  rw [card_biUnion dis]
  apply sum_le_sum
  intro t ht
  have u := h ht
  have e : localBill M (n/t) = F (f t) := by
    unfold f M
    rw [fibre_rep (modpos Y 1) u,scale _ _ (mem_Icc.mp (mem_filter.mp u).1).1]
    rfl
  exact e.le.trans (trivialF _)

theorem sieve_cost {Y : ℕ} (hy : 0 < Y) (sparse : 100*(band Y).card ≤ Y) (m : ℕ) :
    100 * fee Y m (rough (modulus Y 1) m \ safe Y m) ≤ m := by
  let A := rough (modulus Y 1) m \ safe Y m
  have subA : group Y m A ⊆ (band Y).biUnion (multiples m) := by
    intro x hx
    obtain ⟨u,hu,v⟩ := mem_biUnion.mp hx
    obtain ⟨r,b⟩ := mem_sdiff.mp hu
    have bad : ¬ (∀ p ∈ band Y, ¬p ∣ u) := fun g => b (mem_filter.mpr ⟨r,g⟩)
    push Not at bad
    obtain ⟨p,hp,d⟩ := bad
    obtain ⟨vx,e⟩ := mem_filter.mp v
    obtain ⟨px,nx⟩ := mem_Icc.mp (mem_filter.mp vx).1
    have dx : p ∣ x := by
      rw [← e] at d
      exact (dvd_mul_of_dvd_left d _).trans (dvd_of_eq (decomp (modulus Y 1) x))
    exact mem_biUnion.mpr ⟨p,hp,member px nx dx⟩
  have c : fee Y m A ≤ (band Y).card * (m/Y) := by
    refine (fee_card sdiff_subset).trans ((card_le_card subA).trans (card_biUnion_le.trans ?_))
    exact (sum_le_sum (fun p hp => (size m p).trans
      (Nat.div_le_div_left (data hp).1.le hy))).trans (by simp)
  refine (Nat.mul_le_mul_left 100 c).trans ?_
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right _ sparse).trans (Nat.mul_div_le _ _)

theorem strip_sub {Y d : ℕ} (hd : 0 < d) (cop : d.Coprime (modulus Y 1)) (n : ℕ) :
    strip Y n d ⊆ rough (modulus Y 1) n := by
  intro t ht
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
  obtain ⟨a,c⟩ := mem_filter.mp (mem_filter.mp hu).1
  obtain ⟨p,b⟩ := mem_Icc.mp a
  have l := (Nat.le_div_iff_mul_le hd).mp b
  rw [mul_comm] at l
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd p,l⟩,cop.mul_left c⟩

theorem strip_fee {Y d n : ℕ} (hy : 0 < Y) (hd : 0 < d) (sparse : 100*(band Y).card ≤ Y)
    (good : 68*(n/d) ≤ 100*model (modulus Y 1) (n/d)) :
    67*(n/d) ≤ 100*fee Y n (strip Y n d) := by
  have eq : fee Y n (strip Y n d) = fee Y (n/d) (safe Y (n/d)) := by
    rw [fee,strip,sum_image]
    · simp only [fee,Nat.div_div_eq_div_mul]
    · exact fun _ _ _ _ h => mul_left_cancel₀ hd.ne' h
  rw [eq]
  have w : fee Y (n/d) (rough (modulus Y 1) (n/d) \ safe Y (n/d)) +
      fee Y (n/d) (safe Y (n/d)) = model (modulus Y 1) (n/d) :=
    sum_sdiff (filter_subset _ _)
  have v := sieve_cost hy sparse (n/d)
  omega

theorem member_dvd {Y n d t : ℕ} (h : t ∈ strip Y n d) : d ∣ t := by
  obtain ⟨u,_,rfl⟩ := mem_image.mp h
  exact dvd_mul_right _ _

theorem confined_prime {Y n d t r : ℕ} (h : t ∈ strip Y n d) (hr : r ∈ band Y)
    (dv : r ∣ t) : r ∣ d := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp h
  exact (((data hr).2.2.1.dvd_mul).mp dv).resolve_right ((mem_filter.mp hu).2 r hr)

end
end First.Pairs

