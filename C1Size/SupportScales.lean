import Omitted
namespace First.Tiles
open Finset First.Compact Filter Topology Real
noncomputable section

def large (k : ℕ) := ⌈128*(k:ℝ)*log k⌉₊
def short (k : ℕ) := ⌊(k:ℝ)*log k/4⌋₊

theorem log_large : ∀ᶠ k : ℕ in atTop, 4 ≤ log (k:ℝ) :=
  (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 4)

theorem large_spec : ∀ᶠ k : ℕ in atTop,
    k ≤ large k ∧ 128*(k:ℝ)*log k ≤ large k ∧ (large k:ℝ) ≤ 129*k*log k ∧
      log (large k) ≤ 3*log k := by
  filter_upwards [eventually_ge_atTop (129:ℕ),log_large] with k hk l
  have p : (129:ℝ) ≤ k := by exact_mod_cast hk
  have pk : 0 < (k:ℝ) := by linarith
  have b : 128*(k:ℝ)*log k ≤ large k := Nat.le_ceil _
  have e := mul_le_mul_of_nonneg_left l pk.le
  have v : (k:ℝ) ≤ large k := by linarith
  have u : (large k:ℝ) ≤ 129*k*log k := by
    have r := Nat.ceil_lt_add_one (by linarith : (0:ℝ) ≤ 128*k*log k)
    unfold large
    linarith
  refine ⟨by exact_mod_cast v,b,u,?_⟩
  have z : (large k:ℝ) ≤ (k:ℝ)^3 := by
    calc
      _ ≤ _ := u
      _ ≤ (k:ℝ)*k*k := by
        have a := (log_le_sub_one_of_pos pk).trans (sub_le_self _ zero_le_one)
        have ll : 0 ≤ log (k:ℝ) := by linarith
        gcongr
      _ = _ := by ring
  have a := log_le_log (pk.trans_le v) z
  rw [log_pow] at a
  norm_num at a
  exact a

theorem large_band : ∀ᶠ k : ℕ in atTop, 28800+2*k ≤ (Pairs.band (large k)).card := by
  have t : Tendsto large atTop atTop :=
    tendsto_atTop_mono' _ (large_spec.mono (fun _ h => h.1)) tendsto_id
  filter_upwards [eventually_ge_atTop (28800:ℕ),t.eventually Pairs.many_band,
    large_spec,log_large] with k hk g m l
  obtain ⟨i,j,_,w⟩ := m
  have kp : (28800:ℝ) ≤ k := by exact_mod_cast hk
  have a := mul_le_mul_of_nonneg_left w (Nat.cast_nonneg (α:=ℝ) (Pairs.band (large k)).card)
  have z : 0 ≤ log (large k) := log_nonneg (by exact_mod_cast (show 1 ≤ large k by omega))
  have b : 3*(k:ℝ) ≤ (Pairs.band (large k)).card := by
    apply le_of_mul_le_mul_right _ (by linarith : (0:ℝ) < log k)
    linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (show 0 ≤ log (k:ℝ) by linarith)]
  have c : 3*k ≤ (Pairs.band (large k)).card := by exact_mod_cast b
  omega

theorem short_spec : ∀ᶠ k : ℕ in atTop,
    k ≤ short k ∧ (k:ℝ)*log k/8 ≤ short k ∧ (short k:ℝ) ≤ k*log k/4 := by
  filter_upwards [eventually_ge_atTop (2:ℕ),log_large] with k hk l
  have p : (2:ℝ) ≤ k := by exact_mod_cast hk
  have e := mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α:=ℝ) k)
  refine ⟨Nat.le_floor (by linarith),?_,Nat.floor_le (by linarith)⟩
  unfold short
  linarith [Nat.lt_floor_add_one ((k:ℝ)*log k/4)]

theorem short_count : ∀ᶠ k : ℕ in atTop, (short k).primesLE.card ≤ k := by
  have t : Tendsto short atTop atTop :=
    tendsto_atTop_mono' _ (short_spec.mono (fun _ h => h.1)) tendsto_id
  have u : Tendsto (fun k => (short k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp t
  filter_upwards [eventually_ge_atTop (2:ℕ),log_large,short_spec,
    u.eventually (Chebyshev.eventually_primeCounting_le (show (0:ℝ)<1 by norm_num))] with k hk l m h
  obtain ⟨i,_,w⟩ := m
  have p : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have a := log_le_log p (show (k:ℝ) ≤ short k by exact_mod_cast i)
  have b : log 4 + 1 ≤ 4 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  rw [Nat.floor_natCast] at h
  rw [Nat.primesLE_card_eq_primeCounting]
  have g : ((short k).primeCounting:ℝ) ≤ k := by
    apply h.trans
    rw [div_le_iff₀ (by linarith : 0 < log (short k))]
    linarith [mul_le_mul_of_nonneg_right b (Nat.cast_nonneg (α:=ℝ) (short k)),
      mul_le_mul_of_nonneg_left a p.le]
  exact_mod_cast g

end
end First.Tiles

