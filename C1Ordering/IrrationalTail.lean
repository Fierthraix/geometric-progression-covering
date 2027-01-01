import TailCurve

namespace ReverseCover
open Polynomial Complex

variable {x : ℝ} {i j k a b : ℕ}

def Triple (x : ℝ) (i j k a b : ℕ) :=
  (x+j)^(a+b) = (x+i)^a*(x+k)^b

theorem algebraic (ij : i < j) (jk : j < k) (ha : 0 < a) (h : Triple x i j k a b) :
    IsIntegral ℚ (x:ℂ) := by
  have p : IsAlgebraic ℚ (x:ℂ) := by
    refine ⟨(X+C (j:ℚ))^(a+b)-(X+C (i:ℚ))^a*(X+C (k:ℚ))^b,?_,?_⟩
    · intro e
      have s := congrArg (eval (-(j:ℚ))) e
      have n1 : -(j:ℚ)+i ≠ 0 := by linarith [show (i:ℚ)<j by exact_mod_cast ij]
      have n2 : -(j:ℚ)+k ≠ 0 := by linarith [show (j:ℚ)<k by exact_mod_cast jk]
      simp [zero_pow (show a+b ≠ 0 by omega),n1,n2] at s
    · change aeval (x:ℂ) ((X+C (j:ℚ))^(a+b)-(X+C (i:ℚ))^a*(X+C (k:ℚ))^b : ℚ[X]) = 0
      simp only [map_sub,map_pow,map_add,map_mul,aeval_X,map_natCast]
      unfold Triple at h
      exact_mod_cast sub_eq_zero.mpr h
  exact p.isIntegral

theorem transfer (hx : 0 < x) (ir : ∀ r : ℚ, x ≠ r) (hi : IsIntegral ℚ (x:ℂ)) :
    ∃ z : ℂ, z ≠ x ∧ (∀ j : ℕ, z+j ≠ 0) ∧
      ∀ i j k a b : ℕ, Triple x i j k a b → (z+j)^(a+b) = (z+i)^a*(z+k)^b := by
  let L := algebraicClosure ℚ ℂ
  let v : L := ⟨x,mem_algebraicClosure_iff'.mpr hi⟩
  have : IsGalois ℚ L := isGalois_iff.mpr ⟨inferInstance,inferInstance⟩
  have h : ¬ ∀ σ : Gal(L/ℚ), σ v = v := by
    intro all
    obtain ⟨r,e⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed v).mpr all
    have g := congrArg L.val e
    rw [L.val.commutes] at g
    exact ir r (by exact_mod_cast (show (r:ℂ) = x from g).symm)
  obtain ⟨σ,ne⟩ := not_forall.mp h
  refine ⟨L.val (σ v),fun e => ne (L.val.injective e),?_,?_⟩
  · intro n e
    have d : v+n = 0 := by
      apply σ.injective
      apply L.val.injective
      rw [map_add,map_natCast,map_zero,map_add,map_natCast,map_zero]
      exact e
    have q := congrArg L.val d
    rw [map_add,map_natCast,map_zero] at q
    have r : x+n = 0 := by exact_mod_cast (show (x:ℂ)+n = 0 from q)
    linarith
  · intro i j k a b hy
    have d : (v+j)^(a+b) = (v+i)^a*(v+k)^b := by
      apply L.val.injective
      simp only [map_pow,map_add,map_mul,map_natCast]
      change ((x:ℂ)+j)^(a+b) = ((x:ℂ)+i)^a*((x:ℂ)+k)^b
      unfold Triple at hy
      exact_mod_cast hy
    have u := congrArg (fun y => L.val (σ y)) d
    simp only [map_pow,map_add,map_mul,map_natCast] at u
    exact u

theorem log_relation {p q r : ℝ} (u : 0 < p) (v : 0 < r) (h : q^(a+b) = p^a*r^b) :
    ((a:ℝ)+b)*(Real.log q-Real.log p) = b*(Real.log r-Real.log p) := by
  have t := congrArg Real.log h
  rw [Real.log_mul (pow_pos u a).ne' (pow_pos v b).ne',Real.log_pow,Real.log_pow,Real.log_pow] at t
  push_cast at t
  linear_combination t

theorem tail (hx : 0 < x) (ir : ∀ r : ℚ, x ≠ r) :
    ∃ N : ℕ, ∀ i j k a b : ℕ, N ≤ i → i < j → j < k → 0 < a → 0 < b → ¬ Triple x i j k a b := by
  by_cases hi : IsIntegral ℚ (x:ℂ)
  · obtain ⟨z,hz,nz,tr⟩ := transfer hx ir hi
    let h := z.re-x
    let K := normSq (z-x)
    have p : 0 < K := normSq_pos.mpr (sub_ne_zero.mpr hz)
    obtain ⟨T,_,f⟩ := noncollinear h K p
    obtain ⟨N,t⟩ := exists_nat_gt T
    refine ⟨N,?_⟩
    intro i j k a b e ij jk ha _ eq
    have uv : x+i < x+j := by exact add_lt_add_right (by exact_mod_cast ij) _
    have vw : x+j < x+k := by exact add_lt_add_right (by exact_mod_cast jk) _
    have tx : T < x+i := by linarith [show (N:ℝ) ≤ i by exact_mod_cast e]
    apply f _ _ _ tx uv vw
    have id (n : ℕ) : curve h K (Real.log (x+n)) = Real.log (normSq (z+n)) := by
      unfold curve
      rw [Real.exp_log (by positivity)]
      congr 1
      simp only [Q,h,K,normSq_apply,add_re,add_im,sub_re,sub_im,natCast_re,
        natCast_im,ofReal_re,ofReal_im]
      ring
    rw [id,id,id]
    have r := log_relation (show 0 < x+i by positivity) (show 0 < x+k by positivity)
      (show (x+j)^(a+b) = (x+i)^a*(x+k)^b from eq)
    have e' := congrArg normSq (tr i j k a b eq)
    simp only [map_pow,map_mul] at e'
    have s := log_relation (normSq_pos.mpr (nz i)) (normSq_pos.mpr (nz k)) e'
    apply mul_left_cancel₀ (by positivity : (a:ℝ)+b ≠ 0)
    linear_combination (Real.log (normSq (z+k))-Real.log (normSq (z+i)))*r -
      (Real.log (x+k)-Real.log (x+i))*s
  · exact ⟨0,fun _ _ _ _ _ _ ij jk ha _ eq => hi (algebraic ij jk ha eq)⟩

end ReverseCover
