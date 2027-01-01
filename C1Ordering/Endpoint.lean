import Triples
namespace First.Spectrum
open Finset Filter Topology ReverseCover
noncomputable section

variable {b L : ℕ}

theorem pack_saving (s : Scale b L) :
    ∀ᶠ n in atTop, 64 * F (ap 1 b (9*b^2*n)) + b.totient*n ≤ 64*(9*b^2*n) := by
  filter_upwards [entries_card s] with n h
  obtain ⟨U,u,d,r⟩ := thin_matching (entries b L n) (edge b)
    (fun _ hi => (edge_info s hi).1) (edge_thin s n)
  let T := U.biUnion (edge b)
  let A := ap 1 b (9*b^2*n)
  have t : T ⊆ A := by
    intro z hz
    obtain ⟨i,hi,hz⟩ := mem_biUnion.mp hz
    exact (edge_info s (u hi)).2.2 hz
  have e : T.card = U.card*3 := by
    unfold T
    rw [card_biUnion d,sum_congr rfl (fun i hi => (edge_info s (u hi)).1),sum_const,smul_eq_mul]
  have c : F T ≤ U.card*2 :=
    (multi U _).trans ((sum_le_sum fun i hi => (edge_info s (u hi)).2.1).trans (by simp))
  have a := union_le (show A ⊆ T ∪ (A \ T) by rw [union_sdiff_of_subset t])
  have g := card_le_card t
  rw [card_sdiff_of_subset t] at a
  have l : A.card ≤ 9*b^2*n := card_image_le.trans (card_range _).le
  change 64*F A + _ ≤ _
  omega

theorem scale_bound (s : Scale b L) :
    (b.totient:ℝ)/(1152*(b:ℝ)^2) ≤ 1/2-H b := by
  let k := 9*b^2
  have pb := s.pb
  have pk : 0 < k := by unfold k; positivity
  have t : Tendsto (fun n => k*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left _ pk) tendsto_id
  have r := (rational_limit Nat.zero_lt_one pb (Nat.coprime_one_left _) (by norm_num : (0:ℝ)<1)).comp t
  let B : ℝ := 1/2 - (b.totient:ℝ)/(1152*(b:ℝ)^2)
  have h : Tendsto (fun n : ℕ => B + 1/n) atTop (𝓝 B) := by
    simpa only [add_zero] using (tendsto_natCast_atTop_atTop.const_div_atTop (1:ℝ)).const_add B
  apply le_sub_comm.mpr
  apply le_of_tendsto_of_tendsto r h
  filter_upwards [eventually_gt_atTop (0:ℕ),pack_saving s] with n hn z
  have e := at_ap_upper Nat.zero_lt_one pb (by norm_num : (0:ℝ)<1) (k*n)
  change 64 * F (ap 1 b (k*n)) + b.totient*n ≤ 64*(k*n) at z
  have g : 128*(count ((1:ℕ)/(b:ℝ)) 1 (k*n):ℝ) + b.totient*n ≤ 64*((k:ℝ)*n)+64 := by
    exact_mod_cast (show 128*count ((1:ℕ)/(b:ℝ)) 1 (k*n) + b.totient*n ≤ 64*(k*n)+64 by omega)
  change (count ((1:ℕ)/(b:ℝ)) 1 (k*n):ℝ)/↑(k*n:ℕ) ≤ B + 1/n
  unfold B
  rw [Nat.cast_mul, show 1152*(b:ℝ)^2 = 128*k by unfold k; push_cast; ring]
  field_simp
  linarith [show (1:ℝ) ≤ k by exact_mod_cast pk]

theorem endpoint_order : ∀ᶠ b : ℕ in atTop,
    (b.totient:ℝ)/(1152*(b:ℝ)^2) ≤ 1/2-H b ∧
      1/2-H b ≤ (b.totient:ℝ)/(b:ℝ)^2 := by
  filter_upwards [has_scale] with b s
  obtain ⟨L,h⟩ := s
  exact ⟨scale_bound h,totient_bound h.pb⟩

end
end First.Spectrum
