import RationalBlocks

namespace Padded
open Progress Finset Filter Topology
noncomputable section

/-- If rationalOnly is true, require a rational start and ratio.
Each block consists of k positive terms, which need not be integers. -/
def Covers (rationalOnly : Bool) (k n : ℕ) (S : Finset (ℝ × ℝ)) :=
  (∀ p ∈ S, (0 < p.1 ∧ 1 < p.2) ∧ (rationalOnly = true → RationalPair p)) ∧
    ∀ x : ℕ, 0 < x → x ≤ n → ∃ p ∈ S, ∃ j < k, p.1*p.2^j = x

def cost (r : Bool) (k n : ℕ) := sInf {v : ℕ | ∃ S, Covers r k n S ∧ S.card = v}
def rate (r : Bool) (k n : ℕ) : ℝ := (cost r k n:ℝ)/n

def pair (x : ℕ) : ℝ × ℝ := (x+1,2)

theorem valid (x : ℕ) : (0 < (pair x).1 ∧ 1 < (pair x).2) ∧ RationalPair (pair x) := by
  exact ⟨⟨by simp [pair]; positivity, by norm_num [pair]⟩,
     ⟨x+1,1,by decide,by simp [pair]⟩,⟨2,1,by decide,by norm_num [pair]⟩⟩

theorem attained (r : Bool) {k : ℕ} (hk : 0 < k) (n : ℕ) :
    ∃ S, Covers r k n S ∧ S.card = cost r k n := by
  classical
  let S := (range n).image pair
  apply Nat.sInf_mem (s := {v : ℕ | ∃ S, Covers r k n S ∧ S.card = v})
  refine ⟨S.card,S,⟨?_,?_⟩,rfl⟩
  · intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact ⟨(valid i).1,fun _ => (valid i).2⟩
  · intro x hx hn
    refine ⟨pair (x-1),mem_image_of_mem _ (mem_range.mpr (by omega)),0,hk,?_⟩
    simp only [pair,pow_zero,mul_one]
    exact_mod_cast Nat.sub_add_cancel hx

theorem lower (r : Bool) {k : ℕ} (hk : 0 < k) (n : ℕ) :
    ReverseCover.count 1 1 n ≤ cost r k n := by
  obtain ⟨S,h,e⟩ := attained r hk n
  apply Nat.sInf_le (s := {v : ℕ | ∃ S, ReverseCover.Covers 1 1 n S ∧ S.card = v})
  refine ⟨S,⟨fun p hp => (h.1 p hp).1,?_⟩,e⟩
  intro i hi
  obtain ⟨p,hp,j,_,g⟩ := h.2 (i+1) (by omega) hi
  exact ⟨p,hp,j,by simpa [add_comm] using g⟩

theorem rational {k : ℕ} (hk : 0 < k) (n : ℕ) : cost true k n = cost false k n := by
  classical
  apply le_antisymm
  · obtain ⟨S,h,e⟩ := attained false hk n
    choose! f v a d using (fun p : ℝ × ℝ => fun hp : p ∈ S =>
      replace p.1 p.2 (h.1 p hp).1.2)
    have c : Covers true k n (S.image f) := by
      constructor
      · intro p hp
        obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
        exact ⟨v u hu,fun _ => a u hu⟩
      · intro x hx hn
        obtain ⟨p,hp,i,hi,t⟩ := h.2 x hx hn
        obtain ⟨j,hj,g,_⟩ := d p hp x i hx t
        exact ⟨f p,mem_image_of_mem _ hp,j,hj.trans_lt hi,g⟩
    exact (Nat.sInf_le (s := {v : ℕ | ∃ S, Covers true k n S ∧ S.card = v})
      (show (S.image f).card ∈ _ from ⟨_,c,rfl⟩)).trans (card_image_le.trans e.le)
  · obtain ⟨S,h,e⟩ := attained true hk n
    exact Nat.sInf_le (s := {v : ℕ | ∃ S, Covers false k n S ∧ S.card = v})
      ⟨S,⟨fun p hp => ⟨(h.1 p hp).1,by simp⟩,h.2⟩,e⟩

theorem upper (r : Bool) (k m n : ℕ) (hk : m+2 ≤ k) :
    cost r k n ≤ ReverseCover.count 1 1 n + (IntegralGP.bad m n).card := by
  classical
  obtain ⟨T,t,_⟩ := ReverseCover.paired (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<1) n
  obtain ⟨S,h,e⟩ : ∃ S, ReverseCover.Covers 1 1 n S ∧ S.card = ReverseCover.count 1 1 n :=
    Nat.sInf_mem (s := {v : ℕ | ∃ S, ReverseCover.Covers 1 1 n S ∧ S.card = v})
      ⟨T.card,T,t,rfl⟩
  choose! f v a d using (fun p : ℝ × ℝ => fun hp : p ∈ S =>
    replace p.1 p.2 (h.1 p hp).2)
  let g := fun i : ℕ => pair (i-1)
  let U := S.image f ∪ (IntegralGP.bad m n).image g
  have c : Covers r k n U := by
    constructor
    · intro p hp
      rcases mem_union.mp hp with left|right
      · obtain ⟨u,hu,rfl⟩ := mem_image.mp left
        exact ⟨v u hu,fun _ => a u hu⟩
      · obtain ⟨i,_,rfl⟩ := mem_image.mp right
        exact ⟨(valid (i-1)).1,fun _ => (valid (i-1)).2⟩
    · intro x hx hn
      by_cases b : x ∈ IntegralGP.bad m n
      · refine ⟨g x,mem_union_right _ (mem_image_of_mem _ b),0,by omega,?_⟩
        simp only [g,pair,pow_zero,mul_one]
        exact_mod_cast Nat.sub_add_cancel hx
      obtain ⟨p,hp,i,gi⟩ := h.2 (x-1) (by omega)
      have eq : p.1*p.2^i = x := by
        rw [show (x:ℝ) = 1*(1+↑(x-1:ℕ)) by rw [Nat.cast_sub hx]; push_cast; ring]
        exact gi
      obtain ⟨j,_,gj,u,hu,w⟩ := d p hp x i hx eq
      refine ⟨f p,mem_union_left _ (mem_image_of_mem _ hp),j,?_,gj⟩
      by_contra! le
      exact b (IntegralGP.exceptional m hx hn hu ((Nat.pow_dvd_pow u (hk.trans le)).trans w))
  exact (Nat.sInf_le (s := {v : ℕ | ∃ S, Covers r k n S ∧ S.card = v})
    (show U.card ∈ _ from ⟨_,c,rfl⟩)).trans ((card_union_le _ _).trans
      (Nat.add_le_add (card_image_le.trans e.le) card_image_le))

end
end Padded
