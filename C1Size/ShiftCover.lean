import IrrationalTail

namespace ReverseCover
open Progress Finset Filter Topology
noncomputable section

/-- The arithmetic progression has start d*x and positive step d. -/
def Covers (x d : ℝ) (n : ℕ) (S : Finset (ℝ × ℝ)) :=
  (∀ p ∈ S, 0 < p.1 ∧ 1 < p.2) ∧ ∀ j < n, ∃ p ∈ S, d*(x+j) ∈ GP p.1 p.2

def count (x d : ℝ) (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ S, Covers x d n S ∧ S.card = k}

def rate (x d : ℝ) (n : ℕ) := (count x d n : ℝ)/n
def Rates : Set ℝ := {r | ∃ x d : ℝ, 0 < x ∧ 0 < d ∧ liminf (rate x d) atTop = r}
def C₁ := sInf Rates

/-- Asymptotic statement for the interval and the first constant,
including the bounds verified by the separate integer certificates. -/
def IntervalResult : Prop :=
  IsLeast Rates C₁ ∧ Tendsto (rate 1 1) atTop (𝓝 C₁) ∧
    (353953:ℝ)/1000000 < C₁ ∧ C₁ < (367358:ℝ)/1000000

variable {x d u q : ℝ}

theorem paired (hx : 0 < x) (hd : 0 < d) (n : ℕ) :
    ∃ S, Covers x d n S ∧ S.card ≤ (n+1)/2 := by
  classical
  let f := fun j : ℕ => d*(x+j)
  let p := fun i : ℕ => (f (2*i),f (2*i+1)/f (2*i))
  have pos (i : ℕ) : 0 < f i := by unfold f; positivity
  refine ⟨(range ((n+1)/2)).image p,⟨?_,?_⟩,card_image_le.trans (card_range _).le⟩
  · intro r hr
    obtain ⟨i,_,rfl⟩ := mem_image.mp hr
    refine ⟨pos _, (one_lt_div (pos _)).mpr ?_⟩
    exact mul_lt_mul_of_pos_left (add_lt_add_right (by exact_mod_cast
      (show 2*i < 2*i+1 by omega)) _) hd
  · intro i hi
    let j := i/2
    refine ⟨p j,mem_image_of_mem _ (mem_range.mpr (by unfold j; omega)),?_⟩
    have a : i = 2*j ∨ i = 2*j+1 := by unfold j; omega
    change f i ∈ GP (f (2*j)) (f (2*j+1)/f (2*j))
    rcases a with h|h
    · exact ⟨0,by simp [h]⟩
    · refine ⟨1,?_⟩
      dsimp only
      rw [pow_one,mul_div_cancel₀ _ (pos _).ne',h]

theorem half_upper (hx : 0 < x) (hd : 0 < d) (n : ℕ) :
    count x d n ≤ (n+1)/2 := by
  obtain ⟨S,h,k⟩ := paired hx hd n
  exact le_trans (Nat.sInf_le (s := {r | ∃ S, Covers x d n S ∧ S.card = r})
    (show S.card ∈ _ from ⟨S,h,rfl⟩)) k

theorem hit (hd : 0 < d) (hu : 0 < u) (hq : 1 < q) {i j k : ℕ} (ij : i < j) (jk : j < k)
    (a : d*(x+i) ∈ GP u q) (b : d*(x+j) ∈ GP u q) (c : d*(x+k) ∈ GP u q) :
    ∃ r s, 0 < r ∧ 0 < s ∧ Triple x i j k r s := by
  obtain ⟨l,hl⟩ := a
  obtain ⟨m,hm⟩ := b
  obtain ⟨n,hn⟩ := c
  dsimp only at hl hm hn
  have lm : l < m := by
    by_contra! le
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq.le le) hu.le
    rw [hl,hm] at h
    exact h.not_gt (mul_lt_mul_of_pos_left (add_lt_add_right (by exact_mod_cast ij) _) hd)
  have mn : m < n := by
    by_contra! le
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq.le le) hu.le
    rw [hm,hn] at h
    exact h.not_gt (mul_lt_mul_of_pos_left (add_lt_add_right (by exact_mod_cast jk) _) hd)
  have g (y : ℝ) (t : ℕ) (e : u*q^t = d*y) : u/d*q^t = y := by
    rw [div_mul_eq_mul_div,e,mul_div_cancel_left₀ _ hd.ne']
  exact ⟨n-m,m-l,Nat.sub_pos_of_lt mn,Nat.sub_pos_of_lt lm,
    relation _ _ _ lm mn (g _ _ hl) (g _ _ hm) (g _ _ hn)⟩

theorem half_lower (hx : 0 < x) (hd : 0 < d) (ir : ∀ r : ℚ, x ≠ r) :
    ∃ N : ℕ, ∀ n, n-N ≤ 2*count x d n := by
  classical
  obtain ⟨N,e⟩ := tail hx ir
  refine ⟨N,fun n => ?_⟩
  obtain ⟨T,t,_⟩ := paired hx hd n
  obtain ⟨S,h,r⟩ : ∃ S, Covers x d n S ∧ S.card = count x d n :=
    Nat.sInf_mem (s := {r | ∃ S, Covers x d n S ∧ S.card = r}) ⟨T.card,T,t,rfl⟩
  let f := fun p : ℝ × ℝ => (Ico N n).filter fun i : ℕ => d*(x+i) ∈ GP p.1 p.2
  have B (p) (hp : p ∈ S) : (f p).card ≤ 2 := by
    by_contra! bad
    let a := (f p).orderEmbOfFin rfl
    let i : Fin (f p).card := ⟨0,by omega⟩
    let j : Fin (f p).card := ⟨1,by omega⟩
    let k : Fin (f p).card := ⟨2,by omega⟩
    have ij : a i < a j := a.strictMono (by exact Nat.zero_lt_one)
    have jk : a j < a k := a.strictMono (by exact Nat.lt_succ_self 1)
    have m (v) := mem_filter.mp ((f p).orderEmbOfFin_mem rfl v)
    obtain ⟨u,v,hu,hv,q⟩ := hit hd (h.1 p hp).1 (h.1 p hp).2 ij jk
      (m i).2 (m j).2 (m k).2
    exact e _ _ _ _ _ (mem_Ico.mp (m i).1).1 ij jk hu hv q
  have sub : Ico N n ⊆ S.biUnion f := by
    intro i hi
    obtain ⟨p,hp,t⟩ := h.2 i (mem_Ico.mp hi).2
    exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hi,t⟩⟩
  calc
    n-N = (Ico N n).card := (Nat.card_Ico _ _).symm
    _ ≤ (S.biUnion f).card := card_le_card sub
    _ ≤ ∑ p ∈ S, (f p).card := card_biUnion_le
    _ ≤ ∑ _p ∈ S, 2 := sum_le_sum B
    _ = 2*count x d n := by simp [r,mul_comm]

theorem half (hx : 0 < x) (hd : 0 < d) (ir : ∀ r : ℚ, x ≠ r) :
    Tendsto (rate x d) atTop (𝓝 ((1:ℝ)/2)) := by
  obtain ⟨N,k⟩ := half_lower hx hd ir
  have lo : Tendsto (fun n : ℕ => (1:ℝ)/2-N/n) atTop (𝓝 ((1:ℝ)/2)) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := (1:ℝ)/2)).sub (tendsto_natCast_atTop_atTop.const_div_atTop (N:ℝ))
  have hi : Tendsto (fun n : ℕ => (1:ℝ)/2+1/n) atTop (𝓝 ((1:ℝ)/2)) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := (1:ℝ)/2)).add (tendsto_natCast_atTop_atTop.const_div_atTop 1)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have p : 0 < (n:ℝ) := by exact_mod_cast hn
    have e : (n:ℝ) ≤ 2*(count x d n:ℝ)+N := by
      exact_mod_cast (show n ≤ 2*count x d n+N by have := k n; omega)
    unfold rate
    field_simp
    linarith
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have p : 0 < (n:ℝ) := by exact_mod_cast hn
    have e : 2*(count x d n:ℝ) ≤ n+1 := by
      exact_mod_cast (show 2*count x d n ≤ n+1 by have := half_upper hx hd n; omega)
    unfold rate
    field_simp
    linarith

end
end ReverseCover
