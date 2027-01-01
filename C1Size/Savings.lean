import Slices
namespace First.Compact
open Finset First.Shell

def recip (S : Targets) : ℚ := ∑ x ∈ S, 1 / (x:ℚ)

noncomputable def save (S : Targets) : ℚ := (S.card:ℚ) - F S

noncomputable def gain (S : Targets) : ℚ :=
  ∑ x ∈ S, (save (S.filter (· ≤ x)) - save (S.filter (· < x)))/(x:ℚ)

theorem scale_save {r : ℕ} (p : 0 < r) (S : Targets) : save (S.image (r*·)) = save S := by
  have inj : Function.Injective (r*·) := fun _ _ h => mul_left_cancel₀ p.ne' h
  rw [save,scale _ r p,card_image_of_injective _ inj]
  rfl

theorem scale_gain {r : ℕ} (p : 0 < r) (S : Targets) :
    gain (S.image (r*·)) = gain S / r := by
  have inj : Function.Injective (r*·) := fun _ _ h => mul_left_cancel₀ p.ne' h
  rw [gain,gain,sum_image inj.injOn,sum_div]
  apply sum_congr rfl
  intro x _
  have l : ((S.image (r*·)).filter (· ≤ r*x)) = (S.filter (· ≤ x)).image (r*·) := by
    simp [filter_image,Nat.mul_le_mul_left_iff p]
  have t : ((S.image (r*·)).filter (· < r*x)) = (S.filter (· < x)).image (r*·) := by
    simp [filter_image,Nat.mul_lt_mul_left p]
  rw [l,t,scale_save p,scale_save p,Nat.cast_mul,div_div,mul_comm (r:ℚ)]

theorem gain_sum {M : ℕ} {S : Targets} (d : S ⊆ M.divisors) :
    gain S = prefixMass M (fun T => save (S ∩ T)) := by
  have lower (s) (hs : s ∈ M.divisors) : S ∩ localSet M (s-1) = S.filter (· < s) := by
    ext x
    simp only [mem_inter,localSet,mem_filter,mem_Icc]
    by_cases m : x ∈ S
    · have u := d m
      have p := Nat.pos_of_mem_divisors u
      have q := Nat.pos_of_mem_divisors hs
      simp only [m,(Nat.mem_divisors.mp u).1,true_and,and_true]
      omega
    simp [m]
  have upper (s) : S ∩ localSet M s = S.filter (· ≤ s) := by
    ext x
    simp only [mem_inter,localSet,mem_filter,mem_Icc]
    by_cases m : x ∈ S
    · have u := d m
      simp [m,show 1 ≤ x from Nat.pos_of_mem_divisors u,(Nat.mem_divisors.mp u).1]
    simp [m]
  have t : prefixMass M (fun T => save (S ∩ T)) =
      ∑ s ∈ M.divisors, (save (S.filter (· ≤ s)) - save (S.filter (· < s)))/(s:ℚ) :=
    sum_congr rfl fun s hs => by dsimp only; rw [lower s hs,upper]
  rw [t,gain]
  apply sum_subset d
  intro s _ ns
  have e : S.filter (· ≤ s) = S.filter (· < s) := by
    apply filter_congr
    intro x m
    have : x ≠ s := by rintro rfl; contradiction
    omega
  simp [e]

theorem card_step {M s : ℕ} (hs : s ∈ M.divisors) :
    ((localSet M s).card:ℚ) - (localSet M (s-1)).card = 1 := by
  have p := Nat.pos_of_mem_divisors hs
  have m : localSet M s = insert s (localSet M (s-1)) := by
    ext x
    simp only [localSet,mem_filter,mem_insert,mem_Icc]
    by_cases e : x = s
    · subst x
      simp [(Nat.mem_divisors.mp hs).1,show 1 ≤ s from p]
    omega
  have n : s ∉ localSet M (s-1) := fun h => by
    have := (mem_Icc.mp (mem_filter.mp h).1).2
    omega
  rw [m,card_insert_of_notMem n]
  push_cast
  ring

theorem prefix_gain {M : ℕ} (hm : 0 < M) (W : Targets → ℚ) (I : Targets)
    (A : ℕ → Targets) (d : ∀ i ∈ I, A i ⊆ M.divisors)
    (e : ∀ S ⊆ M.divisors, W S = (S.card:ℚ) - ∑ i ∈ I, save (A i ∩ S)) :
    prefixMass M W = recip M.divisors - ∑ i ∈ I, gain (A i) := by
  have bd (n : ℕ) : localSet M n ⊆ M.divisors := fun _ hx =>
    Nat.mem_divisors.mpr ⟨(mem_filter.mp hx).2,hm.ne'⟩
  rw [sum_congr rfl (fun i hi => gain_sum (d i hi)),recip,prefixMass]
  simp only [prefixMass]
  rw [sum_comm (s := I),← sum_sub_distrib]
  apply sum_congr rfl
  intro s hs
  rw [e _ (bd s),e _ (bd (s-1)),← sum_div,sum_sub_distrib,← sub_div]
  congr 1
  linarith [card_step hs]

end First.Compact
