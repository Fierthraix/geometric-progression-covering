import Layers
namespace First.Compact
open Finset First.Shell

noncomputable def slice (Y Z a h i : ℕ) := fibre (key (between Y Z) h) i
  (accepted Y a (between Y Z) h (modulus Z 1).divisors)

theorem mem_small {Y Z a b : ℕ} :
    b ∈ small Y Z a ↔ b ∣ modulus Z 1 ∧ Supported Y.primesLE b ∧
      ∀ p ∈ Y.primesLE, b.factorization p < a := by
  rw [small,mem_filter,box_mem (smallPr Y)]
  exact ⟨fun ⟨⟨_,m⟩,d⟩ => ⟨d,m⟩, fun ⟨d,m⟩ => ⟨⟨Nat.pos_of_dvd_of_pos d (modpos Z 1),m⟩,d⟩⟩

theorem split_mem {Y Z a h i x : ℕ} :
    x ∈ slice Y Z a h i ↔
      ∃ b ∈ small Y Z a, ∃ v, v ∣ modulus Z 1 ∧ Supported (between Y Z) v ∧
        ok (between Y Z) h v ∧ key (between Y Z) h v = i ∧ b*v = x := by
  classical
  let D := between Y Z
  constructor
  · intro m
    obtain ⟨m,e⟩ := mem_filter.mp m
    obtain ⟨mx,bd,px,o⟩ := mem_filter.mp m
    have dx := (Nat.mem_divisors.mp mx).1
    have u (p) (hp : p ∈ D) : (partD D x).factorization p = x.factorization p := by
      rw [part_val (shellPr Y Z),ite_eq_left hp]
    have t : degree D (partD D x) = degree D x := sum_congr rfl u
    have l : partD Y.primesLE x ∈ small Y Z a := by
      refine mem_small.mpr ⟨(part_le (smallPr Y) px).trans dx,part_sup (smallPr Y) x,?_⟩
      intro p hp
      rw [part_val (smallPr Y),ite_eq_left hp]
      exact (bd_iff px Y a).mp bd p hp
    refine ⟨_,l,partD D x,(part_le (shellPr Y Z) px).trans dx,part_sup (shellPr Y Z) x,
      ⟨part_pos (shellPr Y Z) x,?_⟩,?_,factor_split px dx⟩
    · intro high p hp
      rw [u p hp]
      exact o (t ▸ high) p hp
    change key D h (partD D x) = i
    rw [key,t,part_eq (shellPr Y Z) (part_pos (shellPr Y Z) _) (part_sup (shellPr Y Z) _)]
    exact e
  rintro ⟨b,m,v,d,s,⟨pv,o⟩,e,rfl⟩
  obtain ⟨db,sb,bd⟩ := mem_small.mp m
  have pb := Nat.pos_of_dvd_of_pos db (modpos Z 1)
  have px := Nat.mul_pos pb pv
  have split (p) : (b*v).factorization p = b.factorization p + v.factorization p := by
    rw [Nat.factorization_mul pb.ne' pv.ne',Finsupp.add_apply]
  have u (p) (hp : p ∈ D) : (b*v).factorization p = v.factorization p := by
    rw [split,sb p (fun t => apart t hp),zero_add]
  have t : degree D (b*v) = degree D v := sum_congr rfl u
  have w : partD D (b*v) = partD D v :=
    prod_congr rfl fun p hp => by rw [u p hp]
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_,(modpos Z 1).ne'⟩,
    (bd_iff px Y a).mpr ?_,px,?_⟩,?_⟩
  · apply (Nat.factorization_le_iff_dvd px.ne' (modpos Z 1).ne').mp
    intro p
    by_cases hp : p ∈ D
    · rw [u p hp]
      exact ((Nat.factorization_le_iff_dvd pv.ne' (modpos Z 1).ne').mpr d) p
    rw [split,s p hp,add_zero]
    exact ((Nat.factorization_le_iff_dvd pb.ne' (modpos Z 1).ne').mpr db) p
  · intro p hp
    rw [split,s p (apart hp),add_zero]
    exact bd p hp
  · intro high p hp
    rw [u p hp]
    exact o (t ▸ high) p hp
  change key D h (b*v) = i
  rw [key,t,w]
  exact e

theorem zero_slice (Y Z a h : ℕ) : slice Y Z a h 0 = joint Y Z a h := by
  ext x
  rw [split_mem,joint,mem_image]
  constructor
  · rintro ⟨b,m,v,d,s,_,e,rfl⟩
    have l : degree (between Y Z) v ≤ h := by
      by_contra t
      rw [key,ite_eq_right t] at e
      exact (part_pos (shellPr Y Z) v).ne' e
    exact ⟨(b,v),mem_product.mpr ⟨m,mem_low.mpr ⟨d,s,l⟩⟩,rfl⟩
  rintro ⟨⟨b,v⟩,m,rfl⟩
  obtain ⟨mb,mv⟩ := mem_product.mp m
  obtain ⟨d,s,l⟩ := mem_low.mp mv
  exact ⟨b,mb,v,d,s,⟨Nat.pos_of_dvd_of_pos d (modpos Z 1),fun t => (l.not_gt t).elim⟩,
    ite_eq_left l,rfl⟩

theorem other_slice {Y Z a h i x : ℕ} (ni : i ≠ 0) :
    x ∈ slice Y Z a h i ↔ i ∈ high Y Z h ∧ x ∈ (small Y Z a).image (i*·) := by
  rw [split_mem,mem_high,mem_image]
  constructor
  · rintro ⟨b,m,v,d,s,⟨pv,o⟩,e,rfl⟩
    have l : h < degree (between Y Z) v := by
      by_contra! t
      rw [key,ite_eq_left t] at e
      exact ni e.symm
    rw [key,ite_eq_right l.not_ge,part_eq (shellPr Y Z) pv s] at e
    subst i
    exact ⟨⟨d,s,l,o l⟩,b,m,mul_comm _ _⟩
  rintro ⟨⟨d,s,l,k⟩,b,m,rfl⟩
  have p := Nat.pos_of_dvd_of_pos d (modpos Z 1)
  exact ⟨b,m,i,d,s,⟨p,fun _ => k⟩,by rw [key,ite_eq_right l.not_ge,part_eq (shellPr Y Z) p s],
    mul_comm _ _⟩

end First.Compact

