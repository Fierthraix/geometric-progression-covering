import IntegerBlocks

namespace IntegralGP
open Finset Filter Topology
noncomputable section

theorem split (k x : ℕ) : 2^k ∣ x ∨ ∃ i j : ℕ, j < k ∧ x = (2*i+1)*2^j := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rcases Nat.even_or_odd x with ⟨y,rfl⟩ | ⟨y,rfl⟩
    · rw [← two_mul]
      rcases ih y with h | ⟨i,j,h,e⟩
      · left
        rw [pow_succ']
        exact mul_dvd_mul_left _ h
      · exact Or.inr ⟨i,j+1,by omega,by rw [e]; ring⟩
    · exact Or.inr ⟨y,0,by omega,by simp⟩

theorem dyadic (k n : ℕ) (hk : 0 < k) :
    ∃ S, Covers k n S ∧ S.card ≤ (n+1)/2 + n/2^k := by
  let f : ℕ → Block := fun i => ⟨2*i+1,2,1⟩
  let g : ℕ → Block := fun i => ⟨i,2,1⟩
  let S := ((range ((n+1)/2)).image f) ∪ ((multiples n (2^k)).image g)
  refine ⟨S,⟨?_,?_⟩,(card_union_le _ _).trans (Nat.add_le_add
    (card_image_le.trans (card_range _).le) (card_image_le.trans (size _ _)))⟩
  · intro p hp
    rcases mem_union.mp hp with a|b
    · obtain ⟨i,_,rfl⟩ := mem_image.mp a
      simp [f,Valid]
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp b
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      have := (mem_Icc.mp hi).1
      exact ⟨by change 0 < 2^k*i; positivity,Nat.zero_lt_one,Nat.lt_succ_self 1⟩
  · intro x hx hn
    rcases split k x with h|⟨i,j,h,e⟩
    · exact ⟨g x,mem_union_right _ (mem_image_of_mem _ (member hx hn h)),0,hk,by simp [term,g]⟩
    · have z : 2*i+1 ≤ x := by rw [e]; exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
      exact ⟨f i,mem_union_left _ (mem_image_of_mem _ (mem_range.mpr (by omega))),j,h,
        by simp [term,f,e]⟩

theorem upper (k n : ℕ) (hk : 0 < k) : cost k n ≤ (n+1)/2+n/2^k := by
  obtain ⟨S,h,u⟩ := dyadic k n hk
  exact (Nat.sInf_le (s := {r | ∃ S, Covers k n S ∧ S.card = r})
    (show S.card ∈ _ from ⟨S,h,rfl⟩)).trans u

def top (n : ℕ) := Ioc (n/2) n

theorem forced {k m n x : ℕ} {p : Block} (hk : 2*m+4 ≤ k) (v : Valid p)
    (h : Hits p k x) (hx : x ∈ top n \ bad m n) : p.b = 1 := by
  obtain ⟨u,t⟩ := mem_sdiff.mp hx
  obtain ⟨l,r⟩ := mem_Ioc.mp u
  obtain ⟨j,_,e⟩ := h
  obtain ⟨_,hb,ha⟩ := v
  by_contra! ne
  apply t
  by_cases w : m+2 ≤ j
  · apply exceptional m (d := p.a) (by omega) r (by omega)
    rw [← e]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.pow_dvd_pow _ w) _) _
  · apply exceptional m (d := p.b) (by omega) r (by omega)
    rw [← e]
    exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow _ (by omega)) _

theorem unique {k n x y : ℕ} {p : Block} (v : Valid p) (hb : p.b = 1)
    (h : Hits p k x) (g : Hits p k y) (hx : x ∈ top n) (hy : y ∈ top n) : x = y := by
  obtain ⟨i,_,a⟩ := h
  obtain ⟨j,_,b⟩ := g
  simp only [term,hb,one_pow,mul_one] at a b
  obtain ⟨l,r⟩ := mem_Ioc.mp hx
  obtain ⟨w,z⟩ := mem_Ioc.mp hy
  have h2 := v.2.2
  have gap (s t : ℕ) (st : s < t) : p.d*p.a^s*2 ≤ p.d*p.a^t := by
    rw [mul_assoc]
    apply Nat.mul_le_mul_left
    exact (Nat.mul_le_mul_left _ (by omega : 2 ≤ p.a)).trans
      ((pow_succ p.a s).ge.trans (Nat.pow_le_pow_right (by omega) st))
  rcases lt_trichotomy i j with e|e|e
  · have u := gap i j e
    rw [a,b] at u
    omega
  · rw [← a,← b,e]
  · have u := gap j i e
    rw [a,b] at u
    omega

theorem lower (k m n : ℕ) (hk : 2*m+4 ≤ k) :
    n - n/2 ≤ cost k n + (bad m n).card := by
  classical
  obtain ⟨T,t,_⟩ := dyadic k n (by omega)
  obtain ⟨S,h,e⟩ : ∃ S, Covers k n S ∧ S.card = cost k n :=
    Nat.sInf_mem (s := {r | ∃ S, Covers k n S ∧ S.card = r}) ⟨T.card,T,t,rfl⟩
  let U := top n \ bad m n
  let F (p : Block) := U.filter (Hits p k)
  have one (p) (hp : p ∈ S) : (F p).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro x a y b
    obtain ⟨hx,g⟩ := mem_filter.mp a
    obtain ⟨hy,f⟩ := mem_filter.mp b
    exact unique (h.1 _ hp) (forced hk (h.1 _ hp) g hx) g f
      (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1
  have sub : U ⊆ S.biUnion F := by
    intro x hx
    obtain ⟨l,r⟩ := mem_Ioc.mp (mem_sdiff.mp hx).1
    obtain ⟨p,hp,g⟩ := h.2 x (by omega) r
    exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hx,g⟩⟩
  have ub : U.card ≤ cost k n := by
    exact (card_le_card sub).trans (card_biUnion_le.trans
      ((sum_le_sum one).trans (by simp [e])))
  rw [← Nat.card_Ioc,← card_sdiff_add_card_inter (Ioc (n/2) n) (bad m n)]
  exact Nat.add_le_add ub (card_le_card inter_subset_right)

end
end IntegralGP
