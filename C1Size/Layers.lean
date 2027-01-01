import Box
namespace First.Compact
open Finset First.Shell

def prim (D : Targets) := ∏ p ∈ D,p
def small (Y Z a : ℕ) := (box Y.primesLE a).filter (· ∣ modulus Z 1)
def low (Y Z h : ℕ) := (products (between Y Z) h).filter (· ∣ modulus Z 1)
def high (Y Z h : ℕ) := (prim (between Y Z)).divisors \ low Y Z h
def joint (Y Z a h : ℕ) := (small Y Z a ×ˢ low Y Z h).image fun t => t.1*t.2

theorem product_aux {D : Targets} (pr : Pr D) {x h : ℕ} :
    x ∈ products D h → 0 < x ∧ Supported D x ∧ degree D x ≤ h := by
  induction h generalizing x with
  | zero =>
    simp only [products,mem_singleton]
    rintro rfl
    simp [Supported,degree]
  | succ h ih =>
    intro hx
    obtain ⟨⟨u,v⟩,m,rfl⟩ := mem_image.mp hx
    obtain ⟨l,t⟩ := mem_product.mp m
    change v ∈ products D h at t
    obtain ⟨pv,sv,b⟩ := ih t
    change u ∈ insert 1 D at l
    change 0 < u*v ∧ Supported D (u*v) ∧ degree D (u*v) ≤ h+1
    rcases mem_insert.mp l with rfl|l
    · rw [one_mul]
      exact ⟨pv,sv,by omega⟩
    have r := pr u l
    refine ⟨Nat.mul_pos r.pos pv,?_,?_⟩
    · intro p hp
      have ne : p ≠ u := by rintro rfl; contradiction
      simp [Nat.factorization_mul r.ne_zero pv.ne',r.factorization,ne,sv p hp]
    rw [degree_mul r.pos pv,degree_prime r l]
    omega

theorem mem_low {Y Z h x : ℕ} :
    x ∈ low Y Z h ↔ x ∣ modulus Z 1 ∧ Supported (between Y Z) x ∧ degree (between Y Z) x ≤ h := by
  rw [low,mem_filter]
  constructor
  · rintro ⟨u,d⟩
    exact ⟨d,(product_aux (shellPr Y Z) u).2⟩
  rintro ⟨d,s,l⟩
  have px := Nat.pos_of_dvd_of_pos d (modpos Z 1)
  have u := product_mem (shellPr Y Z) px l
  rw [part_eq (shellPr Y Z) px s] at u
  exact ⟨u,d⟩

theorem prim_pos {D : Targets} (pr : Pr D) : 0 < prim D :=
  prod_pos (fun p hp => (pr p hp).pos)

theorem prim_val {D : Targets} (pr : Pr D) (p : ℕ) :
    (prim D).factorization p = if p ∈ D then 1 else 0 := by
  simpa [prim] using (primeprod pr (fun _ => 1) p)

theorem prim_dvd (Y Z : ℕ) : prim (between Y Z) ∣ modulus Z 1 := by
  apply (Nat.factorization_le_iff_dvd (prim_pos (shellPr Y Z)).ne' (modpos Z 1).ne').mp
  intro p
  rw [prim_val (shellPr Y Z)]
  split
  · rename_i hp
    have u := (mem_Ioc.mp (mem_filter.mp hp).1)
    have pr := shellPr Y Z p hp
    apply (pr.pow_dvd_iff_le_factorization (modpos Z 1).ne').mp
    rw [pow_one]
    exact prime_mod (by omega) pr u.2 (Nat.coprime_one_right _)
  exact Nat.zero_le _

theorem prim_iff {D : Targets} (pr : Pr D) {x : ℕ} :
    x ∈ (prim D).divisors ↔ 0 < x ∧ Supported D x ∧ ∀ p ∈ D, x.factorization p < 2 := by
  constructor
  · intro m
    have px := Nat.pos_of_mem_divisors m
    have t := (Nat.factorization_le_iff_dvd px.ne' (prim_pos pr).ne').mpr (Nat.mem_divisors.mp m).1
    refine ⟨px,?_,?_⟩
    · intro p hp
      have b : x.factorization p ≤ (prim D).factorization p := t p
      rw [prim_val pr,ite_eq_right hp] at b
      exact Nat.eq_zero_of_le_zero b
    intro p hp
    have b : x.factorization p ≤ (prim D).factorization p := t p
    rw [prim_val pr,ite_eq_left hp] at b
    omega
  rintro ⟨px,s,b⟩
  refine Nat.mem_divisors.mpr ⟨(Nat.factorization_le_iff_dvd px.ne' (prim_pos pr).ne').mp ?_,
    (prim_pos pr).ne'⟩
  intro p
  rw [prim_val pr]
  split
  · have := b p ‹_›
    omega
  · rw [s p ‹_›]

theorem mem_high {Y Z h x : ℕ} :
    x ∈ high Y Z h ↔ x ∣ modulus Z 1 ∧ Supported (between Y Z) x ∧
      h < degree (between Y Z) x ∧ ∀ p ∈ between Y Z, x.factorization p < 2 := by
  rw [high,mem_sdiff,mem_low]
  constructor
  · rintro ⟨m,n⟩
    have d := (Nat.mem_divisors.mp m).1.trans (prim_dvd Y Z)
    obtain ⟨_,s,b⟩ := (prim_iff (shellPr Y Z)).mp m
    exact ⟨d,s,lt_of_not_ge (fun l => n ⟨d,s,l⟩),b⟩
  rintro ⟨d,s,l,b⟩
  exact ⟨(prim_iff (shellPr Y Z)).mpr ⟨Nat.pos_of_dvd_of_pos d (modpos Z 1),s,b⟩,fun m => l.not_ge m.2.2⟩

end First.Compact
