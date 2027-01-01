import LogGain
namespace First.Shell
open Finset

def products (D : Targets) : ℕ → Targets
  | 0 => {1}
  | k+1 => ((insert 1 D) ×ˢ products D k).image fun v => v.1*v.2

theorem products_size (D : Targets) (k : ℕ) :
    (products D k).card ≤ (D.card+1)^k := by
  induction k with
  | zero => simp [products]
  | succ k ih =>
    rw [products,pow_succ']
    apply card_image_le.trans
    rw [card_product]
    exact Nat.mul_le_mul (card_insert_le _ _) ih

theorem one_product (D : Targets) (k : ℕ) : 1 ∈ products D k := by
  induction k with
  | zero => simp [products]
  | succ k ih =>
    exact mem_image.mpr ⟨(1,1),mem_product.mpr ⟨mem_insert_self _ _,ih⟩,by simp⟩

theorem part_mul {D : Targets} {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    partD D (a*b) = partD D a * partD D b := by
  simp only [partD,Nat.factorization_mul ha.ne' hb.ne',Finsupp.add_apply,pow_add,prod_mul_distrib]

theorem part_prime {D : Targets} {p : ℕ} (hp : p.Prime) (h : p ∈ D) : partD D p = p := by
  unfold partD
  rw [prod_eq_single_of_mem p h,hp.factorization_self,pow_one]
  intro i _ ne
  simp [hp.factorization,ne]

theorem product_mem {D : Targets} (pr : ∀ p ∈ D, Nat.Prime p) {x k : ℕ}
    (px : 0 < x) (h : degree D x ≤ k) : partD D x ∈ products D k := by
  induction k generalizing x with
  | zero =>
    have e (p) (hp : p ∈ D) : x.factorization p = 0 :=
      Nat.eq_zero_of_le_zero ((single_le_sum (fun i _ => Nat.zero_le (x.factorization i)) hp).trans h)
    simp only [products,mem_singleton,partD]
    exact prod_eq_one fun p hp => by rw [e p hp,pow_zero]
  | succ k ih =>
    by_cases z : degree D x = 0
    · have e (p) (hp : p ∈ D) : x.factorization p = 0 :=
        Nat.eq_zero_of_le_zero ((single_le_sum (fun i _ => Nat.zero_le (x.factorization i)) hp).trans z.le)
      have w : partD D x = 1 := prod_eq_one fun p hp => by rw [e p hp,pow_zero]
      rw [w]
      exact one_product D _
    obtain ⟨p,hp,t⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ p ∈ D, x.factorization p) ≠ 0 from z)
    have u := pr p hp
    have dv : p ∣ x := by
      by_contra e
      exact t (Nat.factorization_eq_zero_of_not_dvd e)
    obtain ⟨y,rfl⟩ := dv
    have py := Nat.pos_of_dvd_of_pos (dvd_mul_left _ _) px
    rw [degree_mul u.pos py,degree_prime u hp] at h
    rw [part_mul u.pos py,part_prime u hp,products]
    exact mem_image.mpr ⟨(p,partD D y),mem_product.mpr
      ⟨mem_insert_of_mem hp,ih py (by omega)⟩,rfl⟩

theorem factor_split {Y Z x : ℕ} (px : 0 < x) (dv : x ∣ modulus Z 1) :
    partD Y.primesLE x * partD (between Y Z) x = x := by
  have d : Disjoint Y.primesLE (between Y Z) := by
    apply disjoint_left.mpr
    intro r hr hs
    exact (mem_Ioc.mp (mem_filter.mp hs).1).1.not_ge (Nat.mem_primesLE.mp hr).1
  have h : x.factorization.support ⊆ Y.primesLE ∪ between Y Z := by
    rw [Nat.support_factorization]
    intro p hp
    obtain ⟨pr,w,_⟩ := Nat.mem_primeFactors.mp hp
    by_cases l : p ≤ Y
    · exact mem_union_left _ (Nat.mem_primesLE.mpr ⟨l,pr⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_Ioc.mpr
      ⟨by omega,prime_small pr (w.trans dv)⟩,pr⟩)
  unfold partD
  rw [← prod_union d,← prod_subset h]
  · exact Nat.prod_factorization_pow_eq_self px.ne'
  · intro p _ hp
    rw [Finsupp.notMem_support_iff.mp hp,pow_zero]

theorem dimension {Y Z a h i : ℕ} {S : Targets}
    (dv : ∀ x ∈ S, x ∣ modulus Z 1) :
    let D := between Y Z
    let A := accepted Y a D h S
    (fibre (key D h) i A).card ≤
      (if i = 0 then (D.card+1)^h else 1)*a^Y.primesLE.card := by
  classical
  let D := between Y Z
  let A := accepted Y a D h S
  let V := if i = 0 then products D h else {i}
  let T := Fintype.piFinset (fun _ : ↥Y.primesLE => range a)
  let f := fun x : ℕ => (partD D x,fun p : ↥Y.primesLE => x.factorization p)
  have b : (fibre (key D h) i A).card ≤ (V ×ˢ T).card := by
    apply card_le_card_of_injOn f
    · intro x hx
      obtain ⟨w,e⟩ := mem_filter.mp hx
      obtain ⟨bd,okx⟩ := (mem_filter.mp w).2
      apply mem_product.mpr
      constructor
      · change partD D x ∈ V
        have pos : 0 < partD D x :=
          prod_pos (fun p hp => pow_pos (between_pr _ _ p hp).1.pos _)
        change key D h x = i at e
        unfold V
        rw [← e,key]
        by_cases l : degree D x ≤ h
        · simp only [l,ite_true]
          exact product_mem (fun p hp => (between_pr Y Z p hp).1) okx.1 l
        · simp [l,pos.ne']
      · apply Fintype.mem_piFinset.mpr
        intro p
        obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp p.2
        exact mem_range.mpr (lt_of_not_ge fun t =>
          bd _ (mem_Icc.mpr ⟨pr.two_le,le⟩) ((pr.pow_dvd_iff_le_factorization okx.1.ne').mpr t))
    · intro x hx y hy e
      have aux (v) (hv : v ∈ fibre (key D h) i A) :
          partD Y.primesLE v * partD D v = v := by
        obtain ⟨g,w⟩ := mem_filter.mp (mem_filter.mp hv).1
        exact factor_split w.2.1 (dv _ g)
      obtain ⟨w,z⟩ := Prod.mk.inj e
      have a1 : partD Y.primesLE x = partD Y.primesLE y :=
        prod_congr rfl fun p hp => congrArg (p^·) (congrFun z ⟨p,hp⟩)
      exact (aux _ hx).symm.trans (by rw [a1,w,aux _ hy])
  apply b.trans
  rw [card_product]
  have t : T.card = a^Y.primesLE.card := by
    simp [T,Fintype.card_piFinset]
  rw [t]
  apply Nat.mul_le_mul_right
  unfold V
  split
  · exact products_size _ _
  · simp

end First.Shell
