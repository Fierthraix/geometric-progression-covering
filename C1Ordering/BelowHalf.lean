import Convergence
namespace First.Spectrum
open Finset OddCover Filter Topology ReverseCover
noncomputable section

def strip (b k : ℕ) := (Ico k (2*k)).image (fun i => 1+b*i)

theorem strip_card {b : ℕ} (p : 0 < b) (k : ℕ) : (strip b k).card = k := by
  have inj : Function.Injective (fun i => 1+b*i) :=
    fun i j e => mul_left_cancel₀ p.ne' (Nat.add_left_cancel e)
  rw [strip,card_image_of_injective _ inj,Nat.card_Ico]
  omega

theorem strip_mem {b k x : ℕ} (p : 0 < b) (h : x ∈ strip b k) :
    b*k < x ∧ x ≤ 2*(b*k) ∧ x ≡ 1 [MOD b] := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  obtain ⟨l,u⟩ := mem_Ico.mp hi
  have m := Nat.mul_le_mul_left b l
  have n := Nat.mul_lt_mul_of_pos_left u p
  rw [show b*(2*k) = 2*(b*k) by ring] at n
  exact ⟨by omega,by omega,by simp⟩

theorem strip_cover {b : ℕ} (p : 0 < b) (k : ℕ) :
    F (ap 1 b (2*(b+1)^2*k)) + k ≤ 2*(b+1)^2*k := by
  let m := b+1
  let n := 2*m^2*k
  let I := strip b k
  let T := pack I 1 m (m^2)
  have u : 1 < m := by unfold m; omega
  have v : m < m^2 := by rw [sq]; exact lt_mul_of_one_lt_right (by omega) u
  have pos : ∀ x ∈ I, 0 < x := fun _ hx => (Nat.zero_le _).trans_lt (strip_mem p hx).1
  have dis : (I:Set ℕ).PairwiseDisjoint (packet 1 m (m^2)) := by
    intro x hx y hy ne
    have f (x) (hx : x ∈ I) (y) (hy : y ∈ I) : x < m*y := by
      have a := (strip_mem p hx).2.1
      have r := (strip_mem p hy).1
      exact a.trans_lt (lt_of_lt_of_le (by omega : 2*(b*k) < 2*y) (Nat.mul_le_mul_right _ u))
    have i := f x hx y hy
    have j := f y hy x hx
    have g : m*x < m^2*y := by rw [sq,mul_assoc]; exact Nat.mul_lt_mul_of_pos_left i (by omega)
    have h : m*y < m^2*x := by rw [sq,mul_assoc]; exact Nat.mul_lt_mul_of_pos_left j (by omega)
    have a := f x hx x hx
    have d := f y hy y hy
    have r : m*x ≠ m*y := fun w => ne (mul_left_cancel₀ (by omega : m≠0) w)
    have z : m^2*x ≠ m^2*y := fun w => ne (mul_left_cancel₀ (by positivity : m^2 ≠ 0) w)
    simp only [Function.onFun,disjoint_left,packet,mem_insert,mem_singleton,one_mul]
    intro w hw k
    rcases hw with rfl|rfl|rfl <;> rcases k with k|k|k <;> omega
  obtain ⟨sz,cost⟩ := pack_size Nat.zero_lt_one u v (by ring) pos dis
  have s : T ⊆ ap 1 b n := by
    intro z hz
    obtain ⟨x,hx,t⟩ := mem_biUnion.mp hz
    obtain ⟨_,w,r⟩ := strip_mem p hx
    have l : m^2*x ≤ b*n := (Nat.mul_le_mul_left _ w).trans_eq (by unfold n; ring)
    have a : x ≤ m*x := Nat.le_mul_of_pos_left x (by omega)
    have g := Nat.mul_le_mul_right x v.le
    have e : m ≡ 1 [MOD b] := by simp [m]
    simp only [packet,mem_insert,mem_singleton,one_mul] at t
    rcases t with rfl|rfl|rfl
    · exact member_ap one_pos (pos _ hx) (a.trans (g.trans l)) r
    · exact member_ap one_pos ((pos _ hx).trans_le a) (g.trans l) (by simpa using e.mul r)
    · exact member_ap one_pos ((pos _ hx).trans_le (a.trans g)) l (by simpa using (e.pow 2).mul r)
  have ing : T.card ≤ (ap 1 b n).card := card_le_card s
  have bd : (ap 1 b n).card ≤ n := card_image_le.trans (card_range n).le
  have z := union_le (show ap 1 b n ⊆ T ∪ (ap 1 b n \ T) by rw [union_sdiff_of_subset s])
  rw [card_sdiff_of_subset s] at z
  change F (ap 1 b n) + k ≤ n
  change T.card = 3*I.card at sz
  change F T ≤ 2*I.card at cost
  have e : I.card = k := strip_card p k
  omega

theorem below_half {b : ℕ} (p : 0 < b) :
    H b ≤ 1/2-1/(4*((b:ℝ)+1)^2) := by
  let k := 2*(b+1)^2
  have pk : 0 < k := by unfold k; positivity
  have t : Tendsto (fun i => k*i) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_left _ pk) tendsto_id
  have r := (rational_limit Nat.zero_lt_one p (Nat.coprime_one_left _) (by norm_num : (0:ℝ)<1)).comp t
  have h : Tendsto (fun i : ℕ => 1/2-1/(4*((b:ℝ)+1)^2) + 1/i)
      atTop (𝓝 (1/2-1/(4*((b:ℝ)+1)^2))) := by
    simpa only [add_zero] using (tendsto_natCast_atTop_atTop.const_div_atTop (1:ℝ)).const_add
      (1/2-1/(4*((b:ℝ)+1)^2))
  apply le_of_tendsto_of_tendsto r h
  filter_upwards [eventually_gt_atTop (0:ℕ)] with i hi
  have e := at_ap_upper Nat.zero_lt_one p (by norm_num : (0:ℝ)<1) (k*i)
  have s : F (ap 1 b (k*i)) + i ≤ k*i := strip_cover p i
  have u : 2*(count ((1:ℕ)/ (b:ℝ)) 1 (k*i):ℝ) + i ≤ (k:ℝ)*i+1 := by
    exact_mod_cast (show 2*count ((1:ℕ)/(b:ℝ)) 1 (k*i)+i ≤ k*i+1 by omega)
  change (count ((1:ℕ)/(b:ℝ)) 1 (k*i):ℝ)/(↑(k*i:ℕ)) ≤ _
  rw [Nat.cast_mul]
  have v : (k:ℝ) = 2*((b:ℝ)+1)^2 := by unfold k; push_cast; rfl
  rw [show 4*((b:ℝ)+1)^2 = 2*(k:ℝ) by rw [v];ring]
  field_simp
  linarith [show (1:ℝ) ≤ k by exact_mod_cast pk]

end
end First.Spectrum
