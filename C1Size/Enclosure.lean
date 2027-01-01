import Packets
namespace First.OddCover
open Finset ReverseCover Filter Topology

theorem residual (k : ℕ) : F (allOdd k) ≤ 482856*k := by
  let T := (U k ∪ V k) ∪ W k
  have inc : T ⊆ allOdd k := union_subset (union_subset (subU k) (subV k)) (subW k)
  obtain ⟨a,ca⟩ := sizeU k
  obtain ⟨b,cb⟩ := sizeV k
  obtain ⟨c,cc⟩ := sizeW k
  have i : (I k).card = 8085*k := by rw [I,card_window]; omega
  have j : (J k).card = 3672*k := by rw [J,card_band _ _ (by omega)]; omega
  have l : (K k).card = 1512*k := by rw [K,card_band _ _ (by omega)]; omega
  have card : T.card = 39807*k := by
    unfold T
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨disUW k,disVW k⟩),
      card_union_of_disjoint (disUV k)]
    omega
  have cost : F T ≤ 26538*k := by
    exact (sub _ _).trans ((Nat.add_le_add (sub _ _) cc).trans (by omega))
  have d := card_sdiff_add_card_eq_card inc
  have z : (allOdd k).card = 496125*k := by rw [allOdd,card_window]; omega
  have h : allOdd k ⊆ T ∪ (allOdd k \ T) := by rw [union_sdiff_of_subset inc]
  exact (union_le h).trans (by omega)

theorem upper : C₁ ≤ 978981/2646000 := by
  obtain ⟨L,lim⟩ := core_converges
  have e : C₁ = L/2 := (least lim).csInf_eq
  have t : Tendsto (fun k : ℕ => 8*(165375*k)) atTop atTop :=
    tendsto_atTop_mono (fun k => by dsimp; omega) tendsto_id
  have h : L ≤ 978981/1323000 := by
    apply le_of_tendsto (lim.comp t)
    filter_upwards [eventually_gt_atTop (0:ℕ)] with k hk
    have b := split_chains (165375*k)
    rw [show 4*(165375*k) = 661500*k by ring] at b
    have w := residual k
    unfold allOdd at w
    have v : (F (Icc 1 (8*(165375*k))):ℝ) ≤ 978981*k := by
      exact_mod_cast (show F (Icc 1 (8*(165375*k))) ≤ 978981*k by omega)
    change (F (Icc 1 (8*(165375*k))):ℝ)/(↑(8*(165375*k):ℕ)) ≤ 978981/1323000
    push_cast
    field_simp
    linarith
  rw [e]
  linarith

end First.OddCover
