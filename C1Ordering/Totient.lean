import Spectrum

namespace First.Spectrum
open Finset Filter Topology ReverseCover Real
noncomputable section

theorem tail_two (n : ℕ) : ∑ i ∈ Ioc 0 n, (1:ℝ)/(i:ℝ)^2 ≤ 2 := by
  have s : Ioc 0 n ⊆ insert 1 (Ioc 1 n) := by
    simp only [subset_iff, mem_Ioc, mem_insert]
    omega
  refine (sum_le_sum_of_subset_of_nonneg s (fun _ _ _ => by positivity)).trans ?_
  rw [sum_insert (by simp)]
  norm_num
  have h := telescope (by decide : 0<1) n
  norm_num at h
  linarith

theorem block_tail {b : ℕ} (p : 0 < b) (n : ℕ) :
    squares b n ≤ 2 * (b.totient:ℝ) / (b:ℝ)^2 := by
  let D := (range b).filter fun a => b.Coprime a
  let f := fun i : ℕ => (i/b,i%b)
  let w := fun t : ℕ × ℕ => (1:ℝ) / (t.1:ℝ)^2 / (b:ℝ)^2
  have inj : Function.Injective f := by
    intro i j h
    have h₁ : i/b = j/b := congrArg Prod.fst h
    have h₂ : i%b = j%b := congrArg Prod.snd h
    exact (Nat.mod_add_div i b).symm.trans (by rw [h₁,h₂,Nat.mod_add_div])
  have s : (roots b n).image f ⊆ (Ioc 0 n) ×ˢ D := by
    intro x hx
    obtain ⟨i,h,rfl⟩ := mem_image.mp hx
    obtain ⟨u,c⟩ := mem_filter.mp h
    obtain ⟨l,r⟩ := mem_Ioc.mp u
    refine mem_product.mpr ⟨mem_Ioc.mpr ⟨Nat.div_pos l.le p,(Nat.div_le_self _ _).trans r⟩,
      mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ p),?_⟩⟩
    exact Nat.Coprime.symm (show (i%b).Coprime b from (Nat.mod_modEq i b).gcd_eq.trans c.gcd_eq_one)
  have a : squares b n ≤ ∑ t ∈ (roots b n).image f, w t := by
    rw [sum_image inj.injOn]
    unfold squares
    refine sum_le_sum fun i hi => ?_
    have l := Nat.div_pos (mem_Ioc.mp (mem_filter.mp hi).1).1.le p
    change 1/(i:ℝ)^2 ≤ (1:ℝ)/(↑(i/b):ℝ)^2/(b:ℝ)^2
    rw [← div_mul_eq_div_div]
    have q : (↑(i/b):ℝ)*b ≤ i := by exact_mod_cast Nat.div_mul_le_self i b
    exact one_div_le_one_div_of_le (by positivity) (by rw [← mul_pow]; gcongr)
  refine a.trans ((sum_le_sum_of_subset_of_nonneg s (fun t _ _ => by unfold w; positivity)).trans ?_)
  rw [sum_product]
  simp only [w,sum_const,nsmul_eq_mul,← mul_sum,← sum_div]
  change (b.totient:ℝ) * _ ≤ _
  rw [← mul_div_assoc,mul_comm 2]
  gcongr
  exact tail_two n

theorem totient_bound {b : ℕ} (p : 0 < b) :
    1/2 - H b ≤ (b.totient:ℝ)/(b:ℝ)^2 := by
  have u := separate Nat.zero_lt_one p (Nat.coprime_one_left _)
    (by norm_num : (0:ℝ)<1) (block_tail p)
  rw [Nat.cast_one,mul_div_assoc] at u
  unfold H
  linarith

end
end First.Spectrum
