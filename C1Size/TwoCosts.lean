import Savings
namespace First.Compact
open Finset First.Shell
open scoped Classical

theorem slice_sub (Y Z a h i : ℕ) : slice Y Z a h i ⊆ (modulus Z 1).divisors :=
  fun _ m => (mem_filter.mp (mem_filter.mp m).1).1

theorem payer (Y Z a h : ℕ) {S : Targets} (s : S ⊆ (modulus Z 1).divisors) :
    (charge Y a (between Y Z) h S:ℚ) = (S.card:ℚ) -
      ∑ i ∈ insert 0 (high Y Z h), save (slice Y Z a h i ∩ S) := by
  classical
  let D := between Y Z
  let A := accepted Y a D h S
  let I := insert 0 (high Y Z h)
  let k := key D h
  have cut (i : ℕ) : slice Y Z a h i ∩ S = fibre k i A := by
    ext x
    simp only [slice,fibre,mem_inter,accepted,mem_filter,A,k,D]
    exact ⟨fun ⟨⟨⟨_,u⟩,e⟩,m⟩ => ⟨⟨m,u⟩,e⟩,fun ⟨⟨m,u⟩,e⟩ => ⟨⟨⟨s m,u⟩,e⟩,m⟩⟩
  have map : Set.MapsTo k ↑A ↑I := by
    intro x hx
    by_cases n : k x = 0
    · exact mem_insert.mpr (Or.inl n)
    have m : x ∈ slice Y Z a h (k x) ∩ S := by
      rw [cut]
      exact mem_filter.mpr ⟨hx,rfl⟩
    exact mem_insert_of_mem ((other_slice n).mp (mem_inter.mp m).1).1
  have sz : A.card = ∑ i ∈ I, (fibre k i A).card := card_eq_sum_card_fiberwise map
  have cost : classes D h A = ∑ i ∈ I, F (fibre k i A) := by
    apply sum_subset
    · intro i hi
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      exact map hx
    intro i _ n
    have t : fibre k i A = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
      n (mem_image.mpr ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2⟩)
    rw [t,emptyF]
  have ca : A.card + (localMiss Y a D h S).card = S.card :=
    card_filter_add_card_filter_not (keep Y a D h)
  change ((classes D h A + (localMiss Y a D h S).card:ℕ):ℚ) =
    (S.card:ℚ) - ∑ i ∈ I, save (slice Y Z a h i ∩ S)
  simp only [cut,save,sum_sub_distrib,← Nat.cast_sum,← cost,← sz,← ca,Nat.cast_add]
  ring

theorem high_pos {Y Z h i : ℕ} (hi : i ∈ high Y Z h) : 0 < i :=
  Nat.pos_of_mem_divisors (mem_sdiff.mp hi).1

theorem collapsed (Y Z a h : ℕ) :
    (∑ i ∈ insert 0 (high Y Z h), gain (slice Y Z a h i)) =
    gain (joint Y Z a h) + recip (high Y Z h)*gain (small Y Z a) := by
  have n : 0 ∉ high Y Z h := fun u => (high_pos u).false
  rw [sum_insert n,zero_slice,recip,sum_mul]
  congr 1
  apply sum_congr rfl
  intro i hi
  have p := high_pos hi
  have e : slice Y Z a h i = (small Y Z a).image (i*·) := by
    ext x
    rw [other_slice p.ne',and_iff_right hi]
  rw [e,scale_gain p,one_div,div_eq_mul_inv,mul_comm]

theorem reciprocal_high (Y Z h : ℕ) :
    recip (high Y Z h) = recip (prim (between Y Z)).divisors -
      recip ((low Y Z h).filter (· ∣ prim (between Y Z))) := by
  let Q := prim (between Y Z)
  have p : Q ≠ 0 := (prim_pos (shellPr Y Z)).ne'
  have m : ((low Y Z h).filter (· ∣ Q)) ⊆ Q.divisors :=
    fun _ hx => Nat.mem_divisors.mpr ⟨(mem_filter.mp hx).2,p⟩
  have e : high Y Z h = Q.divisors \ ((low Y Z h).filter (· ∣ Q)) := by
    ext x
    simp only [high,mem_sdiff,mem_filter,Nat.mem_divisors,Q]
    tauto
  rw [e,eq_sub_iff_add_eq]
  exact sum_sdiff m

theorem two_costs (Y Z a j : ℕ) :
    let M := modulus Z 1
    estimate Y Z a j = (M.totient:ℚ)/(2*M) *
      (recip M.divisors - (gain (joint Y Z a (j+1)) +
        recip (high Y Z (j+1))*gain (small Y Z a))) := by
  let M := modulus Z 1
  let D := between Y Z
  let W := fun S => (charge Y a D (j+1) S : ℚ)
  have z : W ∅ = 0 := by simp [W,charge,classes,accepted,localMiss]
  change (total Y a D (j+1) M (M*M):ℚ)/(2*((M:ℚ)*M)) = _
  rw [total,Nat.cast_sum,weighted (modpos Z 1) W z,
    prefix_gain (modpos Z 1) W (insert 0 (high Y Z (j+1))) (slice Y Z a (j+1))
      (fun i _ => slice_sub _ _ _ _ i) (fun _ => payer Y Z a (j+1)),collapsed]

end First.Compact
