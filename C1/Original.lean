import Compare
namespace First
open ReverseCover Finset Filter Topology
noncomputable section

theorem at_ap {a b n : ℕ} {d : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) :
    F (ap a b n) ≤ 2*count ((a:ℝ)/b) d n := by
  classical
  let x := (a:ℝ)/b
  have p : (0:ℝ) < b := by exact_mod_cast hb
  have hx : 0 < x := by unfold x; positivity
  obtain ⟨T,t,_⟩ := paired hx hd n
  obtain ⟨S,h,e⟩ : ∃ S, Covers x d n S ∧ S.card = count x d n :=
    Nat.sInf_mem (s := {r | ∃ S, Covers x d n S ∧ S.card = r}) ⟨T.card,T,t,rfl⟩
  let f := fun p : ℝ × ℝ => ((b:ℝ)/d*p.1,p.2)
  have g : Good (S.image f) := by
    intro v hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    exact ⟨mul_pos (div_pos p hd) (h.1 _ hu).1,(h.1 _ hu).2⟩
  refine (cover g ?_).trans (Nat.mul_le_mul_left _ (card_image_le.trans e.le))
  intro z hz
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  obtain ⟨w,hw,j,r⟩ := h.2 i (mem_range.mp hi)
  refine ⟨f w,mem_image_of_mem _ hw,j,?_⟩
  dsimp only [f,x] at r ⊢
  rw [mul_assoc,r,Nat.cast_add,Nat.cast_mul]
  field_simp

theorem at_interval (n : ℕ) :
    F (Icc 1 n) ≤ 2*count 1 1 n ∧ 2*count 1 1 n ≤ F (Icc 1 n)+1 := by
  classical
  have e : ap 1 1 n = Icc 1 n := by
    ext x
    simp only [ap,mem_image,mem_range,one_mul,mem_Icc]
    constructor
    · rintro ⟨i,l,rfl⟩
      omega
    · rintro ⟨_,_⟩
      exact ⟨x-1,by omega,by omega⟩
  have t := at_ap (n := n) Nat.zero_lt_one Nat.zero_lt_one (by norm_num : (0:ℝ)<1)
  rw [e,Nat.cast_one,div_one] at t
  refine ⟨t,?_⟩
  obtain ⟨P,g,u,v⟩ := physical (Icc 1 n) (fun _ hx => (mem_Icc.mp hx).1)
  have c : Covers 1 1 n P := by
    refine ⟨g,fun i hi => ?_⟩
    obtain ⟨p,hp,w⟩ := v (1+i) (mem_Icc.mpr (by omega))
    exact ⟨p,hp,by simpa using w⟩
  exact le_trans (Nat.mul_le_mul_left _ (Nat.sInf_le (s := {k | ∃ S, Covers 1 1 n S ∧ S.card = k})
    (show P.card ∈ _ from ⟨P,c,rfl⟩))) u

theorem interval_limit {L : ℝ} (h : Tendsto core atTop (𝓝 L)) :
    Tendsto (rate 1 1) atTop (𝓝 (L/2)) := by
  have u : Tendsto (fun n : ℕ => core n/2 + 1/n) atTop (𝓝 (L/2)) := by
    simpa only [add_zero] using
      (h.div_const 2).add (tendsto_natCast_atTop_atTop.const_div_atTop (1:ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (h.div_const 2) u
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have pos : (0:ℝ) < n := by exact_mod_cast hn
    have t : (F (Icc 1 n):ℝ) ≤ 2*count 1 1 n := by exact_mod_cast (at_interval n).1
    unfold core rate
    field_simp
    linarith
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have pos : (0:ℝ) < n := by exact_mod_cast hn
    have t : 2*(count 1 1 n:ℝ) ≤ F (Icc 1 n) + (1:ℝ) := by exact_mod_cast (at_interval n).2
    unfold core rate
    field_simp
    linarith

theorem ratio_bound {x d : ℝ} (hx : 0 < x) (hd : 0 < d) :
    IsBoundedUnder (· ≤ ·) atTop (rate x d) := by
  refine ⟨1,?_⟩
  change ∀ᶠ n in atTop, rate x d n ≤ 1
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact (div_le_one (by exact_mod_cast hn : (0:ℝ) < n)).mpr (by
    exact_mod_cast (show count x d n ≤ n by have := half_upper hx hd n; omega))

theorem cost_compare {a b Y n : ℕ} {d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (co : a.Coprime b) (hd : 0 < d)
    (hy : 0 < Y) (hn : 0 < n) :
    (core n - ((b:ℝ)+1)/Y - (overhead Y a b:ℝ)/n)/2 ≤ rate ((a:ℝ)/b) d n := by
  have p : (0:ℝ) < Y := by exact_mod_cast hy
  have q : (0:ℝ) < n := by exact_mod_cast hn
  have h : F (Icc 1 n) ≤ 2*count ((a:ℝ)/b) d n + (largeLoss Y (b*n)).card +
      (smallLoss Y b n).card + overhead Y a b := by
    have c := comparison hy ha hb co n
    have u := at_ap (n := n) ha hb hd
    omega
  have t : (F (Icc 1 n):ℝ) ≤ 2*count ((a:ℝ)/b) d n + (largeLoss Y (b*n)).card +
      (smallLoss Y b n).card + overhead Y a b := by exact_mod_cast h
  have u : ((largeLoss Y (b*n)).card:ℝ)*Y ≤ (b:ℝ)*n := by exact_mod_cast large_bound Y (b*n) hy
  have v : ((smallLoss Y b n).card:ℝ)*Y ≤ n := by exact_mod_cast small_bound Y b n
  unfold core rate
  field_simp
  linarith [mul_le_mul_of_nonneg_right t p.le]

end
end First
