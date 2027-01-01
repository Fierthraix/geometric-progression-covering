import Parts

namespace First
open Finset ReverseCover
noncomputable section
open scoped Classical

def smallLoss (Y b n : ℕ) := (Icc 1 n).filter fun x => ¬regular (modulus Y b) x

def largeLoss (Y n : ℕ) := (Icc 1 n).filter fun x => ¬Retained Y x

def multiples (n d : ℕ) : Targets := (Icc 1 (n/d)).image (d * ·)

theorem member {x n d : ℕ} (hx : 0 < x) (hn : x ≤ n) (hd : d ∣ x) :
    x ∈ multiples n d := by
  have h := Nat.pos_of_dvd_of_pos hd hx
  exact mem_image.mpr ⟨x/d,mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hx hd) h,
    Nat.div_le_div_right hn⟩,Nat.mul_div_cancel' hd⟩

theorem size (n d : ℕ) : (multiples n d).card ≤ n/d :=
  card_image_le.trans (by simp [Nat.card_Icc])

theorem small_bound (Y b n : ℕ) : (smallLoss Y b n).card * Y ≤ n := by
  let I := (Icc 1 Y).filter fun i : ℕ => 2 ≤ i
  let f (p : ℕ) := multiples n (p^(2*Y))
  have s : smallLoss Y b n ⊆ I.biUnion f := by
    intro x hx
    obtain ⟨h,g⟩ := mem_filter.mp hx
    obtain ⟨u,v⟩ := mem_Icc.mp h
    obtain ⟨p,hp,l,t⟩ := omission u g
    exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨hp,l⟩,member u v t⟩
  have z (i) (hi : i ∈ I) : (f i).card ≤ n/2^(2*Y) :=
    (size _ _).trans (Nat.div_le_div_left (Nat.pow_le_pow_left (mem_filter.mp hi).2 _)
      (by positivity))
  have c : I.card ≤ Y := (card_filter_le _ _).trans (by simp [Nat.card_Icc])
  have h : (smallLoss Y b n).card ≤ Y*(n/2^(2*Y)) := by
    exact (card_le_card s).trans (card_biUnion_le.trans ((sum_le_sum z).trans
      (by simp only [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ c)))
  have p : Y*Y ≤ 2^(2*Y) := by
    rw [two_mul,pow_add]
    exact Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le
  calc
    _ ≤ Y*(n/2^(2*Y))*Y := Nat.mul_le_mul_right _ h
    _ = n/2^(2*Y) * (Y*Y) := by ring
    _ ≤ n/2^(2*Y) * 2^(2*Y) := Nat.mul_le_mul_left _ p
    _ ≤ n := Nat.div_mul_le_self _ _

theorem large_bound (Y n : ℕ) (hY : 0 < Y) : (largeLoss Y n).card * Y ≤ n := by
  let f (i : ℕ) := multiples n ((i+1)^2)
  have s : largeLoss Y n ⊆ (Ico Y n).biUnion f := by
    intro x hx
    obtain ⟨h,g⟩ := mem_filter.mp hx
    obtain ⟨u,v⟩ := mem_Icc.mp h
    have bad : ¬ ∀ p > Y, Nat.Prime p → ¬p^2 ∣ x := fun a => g ⟨u,a⟩
    push Not at bad
    obtain ⟨p,py,hp,d⟩ := bad
    have pn := hp.pos
    have le : p ≤ n := (Nat.le_of_dvd u ((dvd_pow_self p (by decide : 2 ≠ 0)).trans d)).trans v
    refine mem_biUnion.mpr ⟨p-1,mem_Ico.mpr (by omega),?_⟩
    unfold f
    rw [Nat.sub_add_cancel pn]
    exact member u v d
  have b : (largeLoss Y n).card ≤ ∑ i ∈ Ico Y n, n/((i+1)^2) :=
    (card_le_card s).trans (card_biUnion_le.trans (sum_le_sum fun i _ => size n _))
  by_cases hn : n < Y
  · rw [Ico_eq_empty_of_le hn.le,sum_empty] at b
    rw [Nat.eq_zero_of_le_zero b,zero_mul]
    exact Nat.zero_le _
  have cast : ((largeLoss Y n).card:ℝ) ≤ ∑ i ∈ Ico Y n, ((n/((i+1)^2):ℕ):ℝ) := by
    exact_mod_cast b
  have r : ((largeLoss Y n).card:ℝ) ≤ (n:ℝ)/Y := by
    apply cast.trans
    calc
      _ ≤ ∑ i ∈ Ico Y n, (-(n:ℝ)/(↑(i+1:ℕ)) - (-(n:ℝ)/i)) := by
        apply sum_le_sum
        intro i hi
        let t := n/((i+1)^2)
        have u : (t:ℝ)*(i+1:ℝ)^2 ≤ n := by exact_mod_cast Nat.div_mul_le_self n ((i+1)^2)
        have p : (0:ℝ) < i := by exact_mod_cast hY.trans_le (mem_Ico.mp hi).1
        have w : (t:ℝ)*i*(i+1) ≤ n := by
          rw [pow_two,← mul_assoc] at u
          apply le_trans _ u
          gcongr
          linarith
        rw [Nat.cast_add,Nat.cast_one]
        change (t:ℝ) ≤ _
        field_simp
        linarith
      _ ≤ _ := by
        rw [sum_Ico_sub (fun j : ℕ => -(n:ℝ)/j) (le_of_not_gt hn)]
        have pos : (0:ℝ) ≤ (n:ℝ)/n := by positivity
        simp only [neg_div]
        linarith
  exact_mod_cast (le_div_iff₀ (by exact_mod_cast hY : (0:ℝ) < Y)).mp r

end
end First
