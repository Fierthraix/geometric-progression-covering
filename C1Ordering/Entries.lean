import Matching
namespace First.Spectrum
open Finset Filter
noncomputable section
open scoped Classical

abbrev Entry := Σ _ : ℕ, ℕ

def validSeed (b x a : ℕ) := 0 < a ∧ a ≤ b ∧ x^2*a ≡ 1 [MOD b]
def seed (b x : ℕ) := if h : ∃ a, validSeed b x a then Classical.choose h else 1
def mult (b : ℕ) (i : Entry) := seed b i.1 + b*i.2
def entries (b L n : ℕ) :=
  (selected b L).sigma fun x => eligible (seed b x) b L x n

variable {b L n x : ℕ} {i j : Entry}

theorem seed_spec (s : Scale b L) (hx : x ∈ selected b L) :
    validSeed b x (seed b x) := by
  have px := s.pb.trans_le (chosen hx).1
  obtain ⟨f,g⟩ := choose_digit (pow_pos px 2) s.pb ((chosen hx).2.2.pow_left 2) 1
  have u := mem_Icc.mp (rep_mem s.pb (f 1))
  have t : ∃ a, validSeed b x a := by
    refine ⟨rep b (f 1),u.1,u.2,?_⟩
    rw [mul_comm]
    exact ((rep_eq b (f 1)).mul_right (x^2)).trans (by simpa using (g 1).2)
  unfold seed
  rw [dite_eq_left t]
  exact Classical.choose_spec t

theorem entries_card (s : Scale b L) :
    ∀ᶠ n in atTop, b.totient*n ≤ 16*(entries b L n).card := by
  have g : ∀ᶠ n in atTop, ∀ x ∈ selected b L,
      n ≤ 8*(eligible (seed b x) b L x n).card :=
    (eventually_all_finset _).mpr fun _ hx => eligible_count s hx (seed_spec s hx).1
  filter_upwards [g] with n h
  have l := sum_le_sum h
  rw [sum_const,smul_eq_mul,← Finset.mul_sum] at l
  rw [entries,card_sigma]
  have t := Nat.mul_le_mul_right n (many_selected s)
  rw [mul_assoc] at t
  omega

theorem entry_root (hi : i ∈ entries b L n) : i.1 ∈ selected b L :=
  (mem_sigma.mp hi).1

theorem entry_props (s : Scale b L) (hi : i ∈ entries b L n) :
    0 < mult b i ∧ mult b i ≤ b*n ∧ clean b (mult b i) ∧
    i.1^2 * mult b i ≡ 1 [MOD b] ∧
    ∀ y ∈ others b L i.1, ¬remnant b i.1 y ∣ mult b i := by
  obtain ⟨hx,r⟩ := mem_sigma.mp hi
  obtain ⟨h,t⟩ := mem_sdiff.mp r
  obtain ⟨p,q,e⟩ := seed_spec s hx
  have g := Nat.mul_le_mul_left b (show i.2+1 ≤ n from mem_range.mp h)
  rw [Nat.mul_add,mul_one] at g
  unfold mult
  refine ⟨by omega,by omega,?_,?_,?_⟩
  · exact of_not_not fun u => t (mem_union_left _ (mem_filter.mpr ⟨h,u⟩))
  · exact (Nat.ModEq.mul_left _ (show seed b i.1 + b*i.2 ≡ seed b i.1 [MOD b] by simp)).trans e
  intro y hy u
  exact t (mem_union_right _ (mem_biUnion.mpr ⟨y,hy,mem_filter.mpr ⟨h,u⟩⟩))

theorem entry_unique (p : 0 < b) (e : i.1 = j.1) (w : mult b i = mult b j) : i = j := by
  apply Sigma.ext e
  unfold mult at w
  rw [e] at w
  exact heq_of_eq (mul_left_cancel₀ p.ne' (Nat.add_left_cancel w))

theorem middle_unique (s : Scale b L) (hi : i ∈ entries b L n) (hj : j ∈ entries b L n)
    (e : quad b i.1 * mult b i = quad b j.1 * mult b j) : i = j := by
  have a := entry_root hi
  have g : i.1 = j.1 := by
    by_contra h
    exact (entry_props s hi).2.2.2.2 _ (mem_erase.mpr ⟨Ne.symm h,entry_root hj⟩) (rem_dvd s a e)
  rw [← g] at e
  exact entry_unique s.pb g (mul_left_cancel₀ (qpos s a).ne' e)

end
end First.Spectrum
