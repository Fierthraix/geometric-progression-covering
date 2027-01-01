import Entries
namespace First.Spectrum
open Finset OddCover
noncomputable section
open scoped Classical

variable {b L n z : ℕ} {i j : Entry}

def edge (b : ℕ) (i : Entry) :=
  packet (i.1^2) (quad b i.1) ((i.1+b)^2) (mult b i)
def endpoint (b : ℕ) (i : Entry) (z : ℕ) :=
  ∃ r : ℕ, (r = i.1 ∨ r = i.1+b) ∧ r^2*mult b i = z

theorem endpoint_unique (s : Scale b L) (hi : i ∈ entries b L n) (hj : j ∈ entries b L n)
    (a : endpoint b i z) (c : endpoint b j z) : i = j := by
  obtain ⟨x,ex,g⟩ := a
  obtain ⟨y,ey,h⟩ := c
  have t (k : Entry) (hk : k ∈ entries b L n) (r : ℕ) (f : r = k.1 ∨ r = k.1+b) :
      0 < r ∧ r.Coprime b := by
    obtain ⟨l,_,u⟩ := chosen (entry_root hk)
    have p := s.pb
    rcases f with rfl|rfl
    · exact ⟨by omega,u⟩
    exact ⟨by omega,by simpa using u⟩
  obtain ⟨px,cx⟩ := t i hi x ex
  obtain ⟨py,cy⟩ := t j hj y ey
  have e := g.trans h.symm
  have r := clean_factor px cx (entry_props s hj).2.2.1 e
  have v := clean_factor py cy (entry_props s hi).2.2.1 e.symm
  have f := Nat.dvd_antisymm r v
  have := chosen (entry_root hi)
  have := chosen (entry_root hj)
  rw [← f] at e
  exact entry_unique s.pb (by omega) (mul_left_cancel₀ (by positivity : x^2 ≠ 0) e)

theorem edge_thin (s : Scale b L) (n z : ℕ) :
    ((entries b L n).filter fun i => z ∈ edge b i).card ≤ 2 := by
  let T := entries b L n
  let E := T.filter fun i => endpoint b i z
  let M := T.filter fun i => quad b i.1 * mult b i = z
  have a : E.card ≤ 1 := card_le_one.mpr fun _ h _ g =>
    endpoint_unique s (mem_filter.mp h).1 (mem_filter.mp g).1 (mem_filter.mp h).2 (mem_filter.mp g).2
  have d : M.card ≤ 1 := card_le_one.mpr fun _ h _ g =>
    middle_unique s (mem_filter.mp h).1 (mem_filter.mp g).1
      ((mem_filter.mp h).2.trans (mem_filter.mp g).2.symm)
  have u : (entries b L n).filter (fun i => z ∈ edge b i) ⊆ E ∪ M := by
    intro i hi
    obtain ⟨g,h⟩ := mem_filter.mp hi
    simp only [edge,packet,mem_insert,mem_singleton] at h
    rcases h with h|h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨g,_,Or.inl rfl,h.symm⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨g,h.symm⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨g,_,Or.inr rfl,h.symm⟩)
  exact (card_le_card u).trans ((card_union_le _ _).trans (Nat.add_le_add a d))

theorem edge_info (s : Scale b L) (hi : i ∈ entries b L n) :
    (edge b i).card = 3 ∧ F (edge b i) ≤ 2 ∧ edge b i ⊆ ap 1 b (9*b^2*n) := by
  obtain ⟨l,u,_⟩ := chosen (entry_root hi)
  obtain ⟨pw,c,_,e,_⟩ := entry_props s hi
  have pb := s.pb
  have px : 0 < i.1 := by omega
  have f : i.1^2 < quad b i.1 := by
    rw [sq]; exact Nat.mul_lt_mul_of_pos_left (by omega : i.1 < i.1+b) px
  have g : quad b i.1 < (i.1+b)^2 := by
    rw [sq]; exact Nat.mul_lt_mul_of_pos_right (by omega : i.1 < i.1+b) (by omega)
  have m := Nat.mul_lt_mul_of_pos_right f pw
  have t := Nat.mul_lt_mul_of_pos_right g pw
  refine ⟨by simp [edge,packet,m.ne,t.ne,(m.trans t).ne],
    packet_line (by positivity) f (by unfold quad; ring) _ pw,?_⟩
  have p : 0 < i.1^2*mult b i := by positivity
  have bound : (i.1+b)^2*mult b i ≤ b*(9*b^2*n) :=
    (Nat.mul_le_mul (Nat.pow_le_pow_left (show i.1+b ≤ 3*b by omega) 2) c).trans_eq (by ring)
  have r : i.1+b ≡ i.1 [MOD b] := by simp
  intro z hz
  simp only [edge,packet,mem_insert,mem_singleton] at hz
  rcases hz with rfl|rfl|rfl
  · exact member_ap one_pos p (m.le.trans (t.le.trans bound)) e
  · rw [sq] at e
    exact member_ap one_pos (p.trans m) (t.le.trans bound) (((r.mul_left i.1).mul_right _).trans e)
  exact member_ap one_pos (p.trans (m.trans t)) bound (((r.pow 2).mul_right _).trans e)

end
end First.Spectrum
