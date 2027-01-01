import Preset
namespace First.Ordering
open Finset
noncomputable section

def exposure (R a b t : ℕ) :=
  mass ((a+b*t).primeFactors.filter (fun p => R < p ∧ p.Coprime b))

variable {R k D i j p n : ℕ} {C : ℝ} {P : ℕ → Targets} {A B : ℕ → ℕ}

theorem small_primes (R : ℕ) : rich 0 R.primesLE :=
  fun _ hp => ⟨(Nat.mem_primesLE.mp hp).2.pos,(Nat.mem_primesLE.mp hp).2⟩

theorem ancillary {S : Targets} (h : rich R S) (g : S ⊆ n.primeFactors)
    (u : mass (n.primeFactors \ (S ∪ R.primesLE)) ≤ 1/2) :
    fee S * fee R.primesLE / 2 ≤ fee n.primeFactors ∧ fee n.primeFactors ≤ fee S := by
  let W := S ∪ R.primesLE
  let V := n.primeFactors \ W
  have m : rich 0 n.primeFactors := fun _ hp =>
    ⟨(Nat.prime_of_mem_primeFactors hp).pos,Nat.prime_of_mem_primeFactors hp⟩
  have w : rich 0 W := by
    intro p hp
    rcases mem_union.mp hp with a|a
    · exact m _ (g a)
    exact small_primes R _ a
  have v : rich 0 V := fun _ hp => m _ (mem_sdiff.mp hp).1
  have q : rich 0 (W ∪ V) := fun p hp => (mem_union.mp hp).elim (w p) (v p)
  have d : Disjoint S R.primesLE :=
    disjoint_left.mpr fun _ a b => (h _ a).1.not_ge (Nat.mem_primesLE.mp b).1
  have e : Disjoint W V := disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 a
  have b : fee (W ∪ V) ≤ fee n.primeFactors := by
    apply fee_antitone q
    intro p hp
    by_cases a : p ∈ W
    · exact mem_union_left _ a
    exact mem_union_right _ (mem_sdiff.mpr ⟨hp,a⟩)
  refine ⟨le_trans ?_ b,fee_antitone m g⟩
  have h1 : fee W = fee S * fee R.primesLE := prod_union d
  have h2 : fee (W ∪ V) = fee W * fee V := prod_union e
  rw [h2,← h1,div_eq_mul_one_div]
  have a := (fee_mass v).1
  change mass V ≤ _ at u
  exact mul_le_mul_of_nonneg_left (by linarith) (fee_pos w).le

theorem controlled (f : Forms k D A B) (r : D^2 ≤ R) (g : Lists R k C P)
    {a t : ℕ} (pa : 0 < a)
    (w : ∀ j < k, ∀ p ∈ P j, p ∣ form A B j (a+period k P*t))
    (hi : i < k)
    (e : exposure R (form A B i a) (A i * period k P) t ≤ 1/2) :
    fee (P i) * fee R.primesLE / 2 ≤ fee (form A B i (a+period k P*t)).primeFactors ∧
      fee (form A B i (a+period k P*t)).primeFactors ≤ fee (P i) := by
  have pn : 0 < a+period k P*t := by omega
  have pos := pn.trans_le (f.rate i hi pn).1
  apply ancillary (g.prime _ hi) (fun p hp =>
    Nat.mem_primeFactors.mpr ⟨(g.prime _ hi _ hp).2,w i hi p hp,pos.ne'⟩)
  unfold exposure at e
  rw [show form A B i a + A i * period k P * t = form A B i (a+period k P*t)
    by unfold form; ring] at e
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)) e
  intro p hp
  obtain ⟨m,u⟩ := mem_sdiff.mp hp
  obtain ⟨pr,v,_⟩ := Nat.mem_primeFactors.mp m
  have l : R < p := lt_of_not_ge fun q => u (mem_union_right _ (Nat.mem_primesLE.mpr ⟨q,pr⟩))
  have ca : p.Coprime (A i) := pr.coprime_iff_not_dvd.mpr
    fun dv => (f.small r hi l).not_ge (Nat.le_of_dvd (f.pos i hi) dv)
  refine mem_filter.mpr ⟨m,l,ca.mul_right ?_⟩
  apply Nat.Coprime.prod_right
  intro q hq
  apply (Nat.coprime_primes pr (g.all _ hq).2).mpr
  rintro rfl
  obtain ⟨j,hj,c⟩ := mem_biUnion.mp hq
  have z := mem_range.mp hj
  have eq := f.unique r hi z l v (w j z p c)
  exact u (mem_union_left _ (eq.symm ▸ c))

end
end First.Ordering
