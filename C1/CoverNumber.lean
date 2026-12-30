import Intersections

namespace Progress
open Finset Polynomial
noncomputable section

/-- Covers by infinite increasing arithmetic progressions starting at
nonnegative real numbers. Repetitions of a progression can be dropped. -/
def Cover (u q : ℝ) (n : ℕ) (S : Finset (ℝ × ℝ)) :=
  (∀ p ∈ S, 0 ≤ p.1 ∧ 0 < p.2) ∧ ∀ j < n, ∃ p ∈ S, u*q^j ∈ AP p.1 p.2

def Sizes (u q : ℝ) (n : ℕ) := {k : ℕ | ∃ S, Cover u q n S ∧ S.card = k}
def number (u q : ℝ) (n : ℕ) := sInf (Sizes u q n)

variable {u q : ℝ}

theorem trivial_cover (hu : 0 < u) (hq : 1 < q) (n : ℕ) :
    ∃ S, Cover u q n S ∧ S.card ≤ n := by
  classical
  let f := fun i : ℕ => (u*q^i,(1:ℝ))
  refine ⟨(range n).image f,⟨?_,?_⟩,(card_image_le.trans (card_range _).le)⟩
  · intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact ⟨(mul_pos hu (pow_pos (zero_lt_one.trans hq) i)).le,zero_lt_one⟩
  · intro i hi
    exact ⟨f i,mem_image_of_mem _ (mem_range.mpr hi),0,by simp [f]⟩

theorem optimal (hu : 0 < u) (hq : 1 < q) (n : ℕ) :
    ∃ S, Cover u q n S ∧ S.card = number u q n := by
  obtain ⟨T,h,_⟩ := trivial_cover hu hq n
  exact Nat.sInf_mem (show (Sizes u q n).Nonempty from ⟨T.card,T,h,rfl⟩)

theorem upper {S : Finset (ℝ × ℝ)} {n : ℕ} (h : Cover u q n S) :
    number u q n ≤ S.card :=
  Nat.sInf_le (s := Sizes u q n) ⟨S,h,rfl⟩

theorem lower (hu : 0 < u) (hq : 1 < q) (irr : ¬ Radical q) (n : ℕ) :
    n ≤ 3 * number u q n := by
  classical
  obtain ⟨S,H,E⟩ := optimal hu hq n
  let f := fun p : ℝ × ℝ => (range n).filter fun j => u*q^j ∈ AP p.1 p.2
  have cov : range n ⊆ S.biUnion f := by
    intro i hi
    obtain ⟨p,hp,e⟩ := H.2 i (mem_range.mp hi)
    exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hi,e⟩⟩
  calc
    n = (range n).card := (card_range _).symm
    _ ≤ (S.biUnion f).card := card_le_card cov
    _ ≤ ∑ p ∈ S, (f p).card := card_biUnion_le
    _ ≤ ∑ _p ∈ S, 3 := sum_le_sum fun p _ =>
        index_bound (v := p.1) (d := p.2) hu hq irr _ fun _ hi => (mem_filter.mp hi).2
    _ = 3 * number u q n := by simp [E,mul_comm]

theorem attaining_ratio : ∃ q : ℝ, 1 < q ∧ ¬ Radical q ∧ q^5-1 = 6*(q-1) := by
  let f := fun x : ℝ => x^5-6*x+5
  have hc : Continuous f := by unfold f; fun_prop
  obtain ⟨q,⟨a,b⟩,e⟩ := intermediate_value_Ioo (by norm_num : (21:ℝ)/20 ≤ 2) hc.continuousOn
    (show (0:ℝ) ∈ Set.Ioo (f (21/20)) (f 2) from ⟨by norm_num [f],by norm_num [f]⟩)
  have h : 1 < q := by linarith
  unfold f at e
  have eq : q^5-1 = 6*(q-1) := by linarith
  refine ⟨q,h,?_,eq⟩
  intro bad
  obtain ⟨r,hr⟩ := rational_power h (by decide : 0 < 1) (by decide : 1 < 5)
    ⟨6,by simpa using eq⟩ (.inr bad)
  rw [pow_one] at hr
  have iq : IsIntegral ℤ q := by
    refine ⟨X^5-(C 6*X-C 5),monic_X_pow_sub ?_,?_⟩
    · apply lt_of_le_of_lt (degree_sub_le _ _)
      rw [degree_C_mul_X (by decide : (6:ℤ) ≠ 0)]
      exact max_lt (by norm_num) (lt_of_le_of_lt degree_C_le (by norm_num))
    · change aeval q (X^5-(C 6*X-C 5) : ℤ[X]) = 0
      simp only [map_sub,map_mul,map_pow,aeval_X,aeval_C,algebraMap_int_eq,Int.coe_castRingHom]
      push_cast
      linarith
  rw [hr] at iq
  have : IsIntegrallyClosed ℤ := GCDMonoid.toIsIntegrallyClosed
  obtain ⟨w,hw⟩ := IsIntegrallyClosed.isIntegral_iff.mp (isIntegral_ratCast_iff.mp iq)
  have ew : (w:ℚ) = r := hw
  rw [← ew] at hr
  push_cast at hr
  rw [hr] at h b
  have : 1 < w := by exact_mod_cast h
  have : w < 2 := by exact_mod_cast b
  omega

end
end Progress
