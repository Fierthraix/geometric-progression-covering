import SmoothBest
namespace First.Tiles
open Finset First.Compact

def blocks (D S : Targets) := (D ×ˢ S).image (fun t => t.1*t.2)

def Complement (S : Targets) (R : Set ℕ) :=
    (∀ x : ℕ, 0 < x → ∃ t ∈ R, ∃ s ∈ S, t*s = x) ∧
    (∀ t ∈ R, ∀ s ∈ S, ∀ u ∈ R, ∀ b ∈ S, t*s = u*b → t = u ∧ s = b)

theorem smaller {x i s : ℕ} (p : 0 < x) (h : i*s = x) (v : 1 < s) : i < x := by
  have u := Nat.pos_of_dvd_of_pos (show i ∣ x from ⟨s,h.symm⟩) p
  exact (lt_mul_of_one_lt_right u v).trans_eq h

theorem ignores {S : Targets} (t : Tile S) {R : Set ℕ} (c : Complement S R)
    {d : ℕ} (pd : 0 < d) (co : ∀ s ∈ S, d.Coprime s) (x : ℕ) (px : 0 < x) :
    d*x ∈ R ↔ x ∈ R := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    constructor
    · intro m
      obtain ⟨u,hu,s,hs,e⟩ := c.1 x px
      by_cases z : s = 1
      · rw [z,mul_one] at e
        rwa [← e]
      have p := t.1 s hs
      have l := smaller px e (by omega)
      have pu := Nat.pos_of_dvd_of_pos (show u ∣ x from ⟨s,e.symm⟩) px
      have a := (ih u l pu).mpr hu
      exact (z (c.2 _ a s hs _ m 1 t.2.1 (by rw [mul_assoc,e,mul_one])).2).elim
    intro m
    obtain ⟨u,hu,s,hs,e⟩ := c.1 (d*x) (Nat.mul_pos pd px)
    by_cases z : s = 1
    · rw [z,mul_one] at e
      rwa [← e]
    have dx : s ∣ x :=
      (co s hs).symm.dvd_of_dvd_mul_left (e ▸ (dvd_mul_left s u))
    obtain ⟨i,w⟩ := dx
    have v : i*s = x := (mul_comm i s).trans w.symm
    have p := t.1 s hs
    have l := smaller px v (by omega)
    have pi := Nat.pos_of_dvd_of_pos (show i ∣ x from ⟨s,v.symm⟩) px
    have eq : d*i = u := mul_right_cancel₀ p.ne' (by rw [mul_assoc,v,e])
    have a := (ih i l pi).mp (eq.symm ▸ hu)
    exact (z (c.2 i a s hs x m 1 t.2.1 (by rw [v,mul_one])).2).elim

theorem blocks_tile {S D : Targets} (t : Tile S) (u : Tile D)
    (co : ∀ d ∈ D, ∀ s ∈ S, d.Coprime s) : Tile (blocks D S) := by
  obtain ⟨R,c⟩ := t.2.2
  obtain ⟨G,g⟩ := u.2.2
  change Complement S R at c
  change Complement D G at g
  refine ⟨?_,mem_image.mpr ⟨(1,1),mem_product.mpr ⟨u.2.1,t.2.1⟩,by simp⟩,
    {r | 0 < r ∧ r ∈ R ∧ r ∈ G},?_,?_⟩
  · intro x hx
    obtain ⟨⟨d,s⟩,m,rfl⟩ := mem_image.mp hx
    obtain ⟨l,r⟩ := mem_product.mp m
    exact Nat.mul_pos (u.1 d l) (t.1 s r)
  · intro x px
    obtain ⟨r,hr,s,hs,e⟩ := c.1 x px
    have pr := Nat.pos_of_dvd_of_pos (show r ∣ x from ⟨s,e.symm⟩) px
    obtain ⟨v,hv,d,hd,w⟩ := g.1 r pr
    have pv := Nat.pos_of_dvd_of_pos (show v ∣ r from ⟨d,w.symm⟩) pr
    have vr : v ∈ R := (ignores t c (u.1 d hd) (co d hd) v pv).mp (by rwa [mul_comm,w])
    exact ⟨v,⟨pv,vr,hv⟩,d*s,mem_image.mpr ⟨(d,s),mem_product.mpr ⟨hd,hs⟩,rfl⟩,
      by rw [← mul_assoc,w,e]⟩
  intro v hv a ha w hw b hb e
  obtain ⟨⟨d,s⟩,m,rfl⟩ := mem_image.mp ha
  obtain ⟨⟨f,z⟩,n,rfl⟩ := mem_image.mp hb
  obtain ⟨hd,hs⟩ := mem_product.mp m
  obtain ⟨hf,hz⟩ := mem_product.mp n
  have vr : v*d ∈ R := by
    rw [mul_comm]
    exact (ignores t c (u.1 d hd) (co d hd) v hv.1).mpr hv.2.1
  have wr : w*f ∈ R := by
    rw [mul_comm]
    exact (ignores t c (u.1 f hf) (co f hf) w hw.1).mpr hw.2.1
  have eq : (v*d)*s = (w*f)*z := by rw [mul_assoc,mul_assoc]; exact e
  obtain ⟨i,j⟩ := c.2 _ vr _ hs _ wr _ hz eq
  obtain ⟨l,r⟩ := g.2 v hv.2.2 d hd w hw.2.2 f hf i
  exact ⟨l,congrArg₂ (·*·) r j⟩

end First.Tiles
