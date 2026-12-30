import Attainment

/-! Bounded integer coding of arbitrary real GPs on an integer target.
The rational-period lemma is shared with the local fixed-length argument. -/
namespace First
open Finset Progress

abbrev Triple := ℕ × ℕ × ℕ

def candidates (M : ℕ) : Finset Triple :=
  ((Icc 1 M) ×ˢ (Icc 1 M) ×ˢ (Icc 1 M)).filter fun t => t.2.2 < t.2.1

def block (M : ℕ) (A : Targets) (t : Triple) : Targets :=
  A.filter fun x : ℕ => ((range (M+1)).filter fun j => x*t.2.2^j = t.1*t.2.1^j).Nonempty

def dictionary (M : ℕ) (A : Targets) : Finset Targets :=
  ((candidates M).image (block M A)).filter fun S => 2 < S.card

def price (S : Targets) (D : Finset Targets) := 2*D.card + (S \ D.biUnion id).card

def solve (M : ℕ) (A : Targets) : ℕ :=
  (dictionary M A).powerset.inf' (powerset_nonempty _) (price A)

def Frac (q : ℝ) := ∃ a b : ℕ, 0 < b ∧ q*b = a

theorem frac_pow {q : ℝ} (h : Frac q) (j : ℕ) : Frac (q^j) := by
  obtain ⟨a,b,hb,e⟩ := h
  exact ⟨a^j,b^j,pow_pos hb _,by rw [Nat.cast_pow,Nat.cast_pow,← mul_pow,e]⟩

theorem frac_div {q r : ℝ} (h : Frac (q*r)) (t : Frac r) (hr : 0 < r) : Frac q := by
  obtain ⟨a,b,hb,e⟩ := h
  obtain ⟨c,d,hd,g⟩ := t
  have pc : (0:ℝ) < c := by rw [← g]; positivity
  have p : 0 < c := by exact_mod_cast pc
  refine ⟨a*d,c*b,mul_pos p hb,?_⟩
  rw [Nat.cast_mul,Nat.cast_mul,← g,← e]
  ring

theorem period {q : ℝ} (hq : 1 < q) :
    ∃ r : ℝ, 1 < r ∧ Frac r ∧ ∀ j : ℕ, Frac (q^j) → ∃ i ≤ j, q^j = r^i := by
  classical
  by_cases h : ∃ m : ℕ, 0 < m ∧ Frac (q^m)
  · let t := Nat.find h
    obtain ⟨pt,f⟩ := Nat.find_spec h
    refine ⟨q^t,one_lt_pow₀ hq pt.ne',f,fun j g => ?_⟩
    have pos := zero_lt_one.trans hq
    have u : Frac (q^(j%t)*(q^t)^(j/t)) := by rw [← pow_mul,← pow_add,Nat.mod_add_div]; exact g
    have w : Frac (q^(j%t)) := frac_div u (frac_pow f _) (by positivity)
    have z : j%t = 0 := by
      by_contra! ne
      exact Nat.find_min h (Nat.mod_lt j pt) ⟨Nat.pos_of_ne_zero ne,w⟩
    exact ⟨j/t,Nat.div_le_self _ _,by rw [← pow_mul,Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero z)]⟩
  · refine ⟨2,by norm_num,⟨2,1,by decide,by norm_num⟩,fun j g => ?_⟩
    have z : j = 0 := by by_contra! ne; exact h ⟨j,Nat.pos_of_ne_zero ne,g⟩
    exact ⟨0,Nat.zero_le _,by simp [z]⟩

theorem fraction {q : ℝ} (hq : 1 < q) (hr : Frac q) :
    ∃ a b : ℕ, 0 < b ∧ b < a ∧ ∀ (x y j : ℕ), (x:ℝ)*q^j = y →
      (y*b^j = x*a^j ∧ a^j ∣ y) := by
  obtain ⟨u,v,hv,r⟩ := hr
  obtain ⟨a,b,c,ea,eb⟩ := Nat.exists_coprime u v
  have hb : 0 < b := Nat.pos_of_mul_pos_right (eb ▸ hv : 0 < b*Nat.gcd u v)
  have hg : (0:ℝ) < Nat.gcd u v := by exact_mod_cast Nat.gcd_pos_of_pos_right _ hv
  have rel : q*b = a := by
    apply mul_right_cancel₀ hg.ne'
    rw [mul_assoc,← Nat.cast_mul,← Nat.cast_mul,← ea,← eb,r]
  have ab : b < a := by
    have pos : (0:ℝ) < b := by exact_mod_cast hb
    have : (b:ℝ) < a := by rw [← rel]; nlinarith
    exact_mod_cast this
  refine ⟨a,b,hb,ab,fun x y j e => ?_⟩
  have z : y*b^j = x*a^j := by
    have t : (y:ℝ)*(b:ℝ)^j = (x:ℝ)*(a:ℝ)^j := by rw [← e,mul_assoc,← mul_pow,rel]
    exact_mod_cast t
  refine ⟨z,(c.pow j j).dvd_of_dvd_mul_right ?_⟩
  rw [z]
  exact dvd_mul_left _ _

theorem encode {S A : Targets} {u q : ℝ} {M : ℕ} (sm : S ⊆ A) (bd : A ⊆ Icc 1 M)
    (hq : 1 < q) (g : On S u q) (sz : 2 < S.card) :
    ∃ B ∈ dictionary M A, S ⊆ B := by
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
      ∃ j ≤ M, y*b^j = x*a^j ∧ (y ≠ x → a ≤ M) := by
    obtain ⟨n,t⟩ := g y hy
    have v : i ≤ n := Nat.find_min' hit ⟨y,hy,t⟩
    have p : (x:ℝ)*q^(n-i) = y := by rw [← e,mul_assoc,← pow_add,Nat.add_sub_of_le v]; exact t
    obtain ⟨j,_,h⟩ := l (n-i) ⟨y,x,px,by rwa [mul_comm]⟩
    rw [h] at p
    obtain ⟨eq,d⟩ := k x y j p
    obtain ⟨py,my⟩ := mem_Icc.mp (bd (sm hy))
    have le := (Nat.le_of_dvd py d).trans my
    have jm := (Nat.lt_two_pow_self (n := j)).le.trans
      ((Nat.pow_le_pow_left (by omega : 2 ≤ a) _).trans le)
    refine ⟨j,jm,eq,fun ne => (Nat.le_self_pow ?_ a).trans le⟩
    rintro rfl
    simp [ne] at eq
  have ns : ¬ S ⊆ {x} := by
    intro h
    have t := card_le_card h
    rw [card_singleton] at t
    omega
  obtain ⟨y,hy,ne⟩ := not_subset.mp ns
  have am := (w y hy).choose_spec.2.2 (by simpa using ne)
  have can : (x,a,b) ∈ candidates M := by
    simp only [candidates,mem_filter,mem_product,mem_Icc]
    omega
  have h : S ⊆ block M A (x,a,b) := by
    intro t ht
    obtain ⟨j,hj,z',_⟩ := w t ht
    exact mem_filter.mpr ⟨sm ht,j,mem_filter.mpr ⟨mem_range.mpr (by omega),z'⟩⟩
  exact ⟨_,mem_filter.mpr ⟨mem_image_of_mem _ can,sz.trans_le (card_le_card h)⟩,h⟩

theorem decode {M : ℕ} {A B : Targets} (h : B ∈ dictionary M A) : F B ≤ 2 := by
  obtain ⟨⟨x,a,b⟩,m,rfl⟩ := mem_image.mp (mem_filter.mp h).1
  simp only [candidates,mem_filter,mem_product,mem_Icc] at m
  have px : (0:ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have pb : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have ab : (b:ℝ) < a := by exact_mod_cast (show b < a by omega)
  apply cheap (.line px ((one_lt_div pb).mpr ab) ?_)
  intro y hy
  obtain ⟨j,hj⟩ := (mem_filter.mp hy).2
  have eq := (mem_filter.mp hj).2
  refine ⟨j,?_⟩
  dsimp only
  rw [div_pow,← mul_div_assoc]
  exact (div_eq_iff (by positivity : (b:ℝ)^j ≠ 0)).mpr (by exact_mod_cast eq.symm)

end First
