import PowerLine

namespace Progress
open Polynomial Complex
variable {q : ℝ} {a b c : ℕ}

def RationalGap (q : ℝ) (a b : ℕ) := ∃ r : ℚ, q^b-1 = (r:ℝ)*(q^a-1)
def Radical (q : ℝ) := ∃ k : ℕ, 0 < k ∧ ∃ r : ℚ, q^k = (r:ℝ)

theorem integral (ha : 0 < a) (hb : a < b) (eq : RationalGap q a b) :
    IsIntegral ℚ (q:ℂ) := by
  obtain ⟨r,hr⟩ := eq
  have h : IsAlgebraic ℚ (q:ℂ) := by
    refine ⟨(X^b-1)-C r*(X^a-1),?_,?_⟩
    · intro e
      have p := congrArg (fun f : ℚ[X] => f.coeff b) e
      simp [coeff_X_pow,coeff_one,coeff_C_mul,hb.ne', (ha.trans hb).ne'] at p
    · change aeval (q:ℂ) ((X^b-1)-C r*(X^a-1) : ℚ[X]) = 0
      simp only [map_sub,map_pow,aeval_X,map_one,map_mul,aeval_C]
      change (q:ℂ)^b-1-(r:ℂ)*((q:ℂ)^a-1) = 0
      exact_mod_cast sub_eq_zero.mpr hr
  exact h.isIntegral

/-- Two rationally related gaps together with a third gap or a rational
power force rationality at the first gap. -/
theorem rational_power (hq : 1 < q) (ha : 0 < a) (hb : a < b) (e : RationalGap q a b)
    (more : (∃ c, b < c ∧ RationalGap q a c) ∨ Radical q) :
    ∃ r : ℚ, q^a = (r:ℝ) := by
  let L := algebraicClosure ℚ ℂ
  let v : L := ⟨q,mem_algebraicClosure_iff'.mpr (integral ha hb e)⟩
  have vp : v ≠ 0 := by
    intro bad
    have g := congrArg L.val bad
    rw [map_zero] at g
    exact (zero_lt_one.trans hq).ne' (by exact_mod_cast (show (q:ℂ) = 0 from g))
  have vn : v^a ≠ 1 := by
    intro bad
    have g := congrArg L.val bad
    rw [map_pow,map_one] at g
    exact (one_lt_pow₀ hq ha.ne').ne' (by exact_mod_cast (show (q:ℂ)^a = 1 from g))
  have : IsGalois ℚ L := isGalois_iff.mpr ⟨inferInstance,inferInstance⟩
  have hr : v^a ∈ Set.range (algebraMap ℚ L) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro σ
    let z := L.val (σ v)
    have nz : z ≠ 0 := (map_ne_zero L.val).mpr ((map_ne_zero σ).mpr vp)
    have za : z^a ≠ 1 := by
      intro r
      unfold z at r
      rw [← map_pow,← map_pow] at r
      exact vn (σ.injective (L.val.injective (by rw [map_one,map_one]; exact r)))
    let h := (z^a-1)/((q:ℂ)^a-1)
    have den : (q:ℂ)^a-1 ≠ 0 :=
      sub_ne_zero.mpr (by exact_mod_cast (one_lt_pow₀ hq ha.ne').ne')
    have nh : h ≠ 0 := div_ne_zero (sub_ne_zero.mpr za) den
    have fa : Line q z h a := by
      unfold Line h
      rw [div_mul_cancel₀ _ den]
      ring
    have at_gap (j : ℕ) (f : RationalGap q a j) : Line q z h j := by
      obtain ⟨r,k⟩ := f
      have g : (q:ℂ)^j-1 = (r:ℂ)*((q:ℂ)^a-1) := by exact_mod_cast k
      have t : v^j-1 = (r:L)*(v^a-1) := by
        apply L.val.injective
        simp only [map_sub,map_pow,map_mul,map_one,map_ratCast]
        exact g
      have u : z^j-1 = (r:ℂ)*(z^a-1) := by
        have eq := congrArg (fun s => L.val (σ s)) t
        simp only [map_sub,map_pow,map_mul,map_one,map_ratCast] at eq
        exact eq
      unfold Line h
      rw [show (q:ℂ)^j = 1+r*((q:ℂ)^a-1) by linear_combination g,add_sub_cancel_left]
      rw [← mul_assoc,mul_comm _ (r:ℂ),mul_assoc,div_mul_cancel₀ _ den]
      linear_combination u
    have fb := at_gap b e
    apply L.val.injective
    rw [map_pow,map_pow,map_pow]
    apply fixed_slope hq ha hb fa fb
    rcases more with ⟨c,hc,k⟩|⟨k,hk,r,eq⟩
    · exact equal_modulus hq ha hb hc nz nh fa fb (at_gap c k)
    · have e' : v^k = (r:L) := by
        apply L.val.injective
        rw [map_pow,map_ratCast]
        change (q:ℂ)^k = (r:ℂ)
        exact_mod_cast eq
      have f : z^k = (q:ℂ)^k := by
        unfold z
        rw [← map_pow,← map_pow,e',map_ratCast,map_ratCast]
        exact_mod_cast eq.symm
      apply (pow_left_inj₀ (normSq_nonneg z) (sq_nonneg q) hk.ne').mp
      rw [← map_pow,f,map_pow,normSq_ofReal,pow_two]
  obtain ⟨r,h⟩ := hr
  have e' := congrArg L.val h
  rw [map_pow,L.val.commutes] at e'
  exact ⟨r,by exact_mod_cast (show (q:ℂ)^a = (r:ℂ) from e'.symm)⟩

end Progress
