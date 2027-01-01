import Dimension
namespace First.Sparse
open Finset Progress

def seeds (M : ℕ) (A : Targets) :=
  (A ×ˢ A ×ˢ Icc 1 (Nat.log 2 M)).filter fun t => t.1 < t.2.1

def line (M : ℕ) (A : Targets) (t : Triple) :=
  A.filter fun z => ((range (Nat.log 2 M+1)).filter fun j =>
    z^t.2.2*t.1^j = t.1^t.2.2*t.2.1^j).Nonempty

def lines (M : ℕ) (A : Targets) :=
  ((seeds M A).image (line M A)).filter fun B => 2 < B.card

theorem count (M : ℕ) (A : Targets) :
    (lines M A).card ≤ A.card * (A.card * Nat.log 2 M) := by
  refine (card_filter_le _ _).trans (card_image_le.trans ((card_filter_le _ _).trans ?_))
  simp [Nat.card_Icc]

theorem encode {S A : Targets} {u q : ℝ} {M : ℕ} (sm : S ⊆ A) (bd : A ⊆ Icc 1 M)
    (hq : 1 < q) (g : On S u q) (sz : 2 < S.card) :
    ∃ B ∈ lines M A, S ⊆ B := by
  classical
  obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0 < S.card)
  have hit : ∃ i : ℕ, ∃ x ∈ S, u*q^i = x := by
    obtain ⟨i,t⟩ := g z hz
    exact ⟨i,z,hz,t⟩
  let i := Nat.find hit
  obtain ⟨x,hx,e⟩ := Nat.find_spec hit
  change u*q^i = x at e
  obtain ⟨px,bx⟩ := mem_Icc.mp (bd (sm hx))
  obtain ⟨r,gt,f,l⟩ := period hq
  obtain ⟨a,b,hb,ab,k⟩ := fraction gt f
  have w (y : ℕ) (hy : y ∈ S) :
      ∃ j ≤ Nat.log 2 M, (x:ℝ)*r^j = y := by
    obtain ⟨n,t⟩ := g y hy
    have v : i ≤ n := Nat.find_min' hit ⟨y,hy,t⟩
    have p : (x:ℝ)*q^(n-i) = y := by rw [← e,mul_assoc,← pow_add,Nat.add_sub_of_le v]; exact t
    obtain ⟨j,_,h⟩ := l (n-i) ⟨y,x,px,by rwa [mul_comm]⟩
    rw [h] at p
    obtain ⟨_,d⟩ := k x y j p
    obtain ⟨py,my⟩ := mem_Icc.mp (bd (sm hy))
    have le := (Nat.le_of_dvd py d).trans my
    have jm := Nat.le_log_of_pow_le (by decide : 1 < 2)
      ((Nat.pow_le_pow_left (by omega : 2 ≤ a) _).trans le)
    exact ⟨j,jm,p⟩
  have ns : ¬ S ⊆ {x} := by
    intro h
    have t := card_le_card h
    rw [card_singleton] at t
    omega
  obtain ⟨y,hy,ne⟩ := not_subset.mp ns
  obtain ⟨j,hj,e1⟩ := w y hy
  have nxy : y ≠ x := by simpa using ne
  have pos : 0 < j := by
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0,pow_zero,mul_one] at e1
    exact nxy (by exact_mod_cast e1.symm)
  have xy : x < y := by
    have p : (0:ℝ) < x := by exact_mod_cast px
    have t : (x:ℝ) < (y:ℝ) := by
      rw [← e1]
      exact lt_mul_of_one_lt_right p (one_lt_pow₀ gt pos.ne')
    exact_mod_cast t
  have can : (x,y,j) ∈ seeds M A :=
    mem_filter.mpr ⟨mem_product.mpr ⟨sm hx,mem_product.mpr
      ⟨sm hy,mem_Icc.mpr ⟨pos,hj⟩⟩⟩,xy⟩
  have incl : S ⊆ line M A (x,y,j) := by
    intro v hv
    obtain ⟨m,hm,e2⟩ := w v hv
    have eq : (v:ℝ)^j*(x:ℝ)^m = (x:ℝ)^j*(y:ℝ)^m := by
      rw [← e2,← e1,mul_pow,mul_pow,← pow_mul,← pow_mul]
      ring
    exact mem_filter.mpr ⟨sm hv,m,mem_filter.mpr ⟨mem_range.mpr (by omega),by
      change v^j*x^m = x^j*y^m
      exact_mod_cast eq⟩⟩
  exact ⟨_,mem_filter.mpr ⟨mem_image_of_mem _ can,sz.trans_le (card_le_card incl)⟩,incl⟩

theorem decode {M : ℕ} {A B : Targets} (bd : A ⊆ Icc 1 M)
    (h : B ∈ lines M A) : F B ≤ 2 := by
  obtain ⟨⟨x,y,j⟩,m,rfl⟩ := mem_image.mp (mem_filter.mp h).1
  simp only [seeds,mem_filter,mem_product,mem_Icc] at m
  obtain ⟨⟨hx,_,hj,_⟩,l⟩ := m
  have p : (0:ℝ) < x := by exact_mod_cast (mem_Icc.mp (bd hx)).1
  have q : (1:ℝ) < y/x := (one_lt_div p).mpr (by exact_mod_cast l)
  have pj : 0 < j := hj
  let r := ((y:ℝ)/x)^((j:ℝ)⁻¹)
  have gt : 1 < r := Real.one_lt_rpow q (by positivity)
  have eq : (x:ℝ)*r^j = y := by
    unfold r
    rw [Real.rpow_inv_natCast_pow (zero_le_one.trans q.le) pj.ne',mul_div_cancel₀ _ p.ne']
  apply cheap (Plan.line p gt ?_)
  intro v hv
  obtain ⟨_,k,hk⟩ := mem_filter.mp hv
  have t : v^j*x^k = x^j*y^k := (mem_filter.mp hk).2
  have w : (v:ℝ)^j*(x:ℝ)^k = (x:ℝ)^j*(y:ℝ)^k := by exact_mod_cast t
  refine ⟨k,?_⟩
  change (x:ℝ)*r^k = v
  have rr := zero_lt_one.trans gt
  apply (pow_left_inj₀ (by positivity) (by positivity) pj.ne').mp
  apply mul_right_cancel₀ (pow_ne_zero k p.ne')
  rw [w,← eq,mul_pow,mul_pow,← pow_mul,← pow_mul]
  ring

end First.Sparse
