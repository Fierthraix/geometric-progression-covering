import Separation
namespace First.Spectrum
open Finset Filter Topology ReverseCover
noncomputable section

theorem at_ap_upper {a b : ℕ} {d : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (n : ℕ) :
    2*count ((a:ℝ)/b) d n ≤ F (ap a b n) + 1 := by
  classical
  have p : (0:ℝ) < b := by exact_mod_cast hb
  have pos (x) (hx : x ∈ ap a b n) : 0 < x := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    omega
  obtain ⟨T,g,u,v⟩ := physical (ap a b n) pos
  let f := fun q : ℝ × ℝ => (d/(b:ℝ)*q.1,q.2)
  have c : Covers ((a:ℝ)/b) d n (T.image f) := by
    constructor
    · intro x hx
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
      exact ⟨mul_pos (div_pos hd p) (g _ hq).1,(g _ hq).2⟩
    intro i hi
    obtain ⟨q,hq,j,e⟩ := v (a+b*i) (mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩)
    refine ⟨f q,mem_image_of_mem _ hq,j,?_⟩
    dsimp only at e
    dsimp [f]
    rw [mul_assoc,e,Nat.cast_add,Nat.cast_mul]
    field_simp
  have m : count ((a:ℝ)/b) d n ≤ (T.image f).card := Nat.sInf_le (s:={k |
    ∃ S, Covers ((a:ℝ)/b) d n S ∧ S.card = k}) ⟨_,c,rfl⟩
  exact (Nat.mul_le_mul_left _ (m.trans card_image_le)).trans u

theorem integer_limit {m : ℕ} {d : ℝ} (hm : 0 < m) (hd : 0 < d) :
    Tendsto (rate m d) atTop (𝓝 C₁) := by
  obtain ⟨L,lim⟩ := core_converges
  have e : C₁ = L/2 := (least lim).csInf_eq
  have p : Tendsto (fun n : ℕ => (core n - m/(n:ℝ))/2) atTop (𝓝 (L/2)) := by
    simpa using (lim.sub (tendsto_natCast_atTop_atTop.const_div_atTop (m:ℝ))).div_const 2
  have q : Tendsto (fun n : ℕ => (core n + ((m:ℝ)+1)/n)/2) atTop (𝓝 (L/2)) := by
    simpa using (lim.add (tendsto_natCast_atTop_atTop.const_div_atTop ((m:ℝ)+1))).div_const 2
  have up (n) : F (ap m 1 n) ≤ F (Icc 1 n) + m := by
    have a : ap m 1 n ⊆ Icc 1 n ∪ Ioc n (n+m) := by
      intro x hx
      obtain ⟨i,h,rfl⟩ := mem_image.mp hx
      have := mem_range.mp h
      simp only [mem_union,mem_Icc,mem_Ioc,one_mul]
      omega
    simpa [Nat.card_Ioc] using union_le a
  have low (n) : F (Icc 1 n) ≤ F (ap m 1 n) + m := by
    have a : Icc 1 n ⊆ ap m 1 n ∪ Icc 1 m := by
      intro x hx
      obtain ⟨p,r⟩ := mem_Icc.mp hx
      by_cases h : m ≤ x
      · exact mem_union_left _ (mem_image.mpr ⟨x-m,mem_range.mpr (by omega),by simp [Nat.add_sub_of_le h]⟩)
      exact mem_union_right _ (mem_Icc.mpr ⟨p,by omega⟩)
    simpa [Nat.card_Icc] using union_le a
  rw [e]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' p q
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have u := at_ap (n:=n) hm zero_lt_one hd
    rw [Nat.cast_one,div_one] at u
    have v : (F (Icc 1 n):ℝ) ≤ 2*(count m d n:ℝ)+m := by
      exact_mod_cast ((low n).trans (Nat.add_le_add_right u _))
    unfold core rate
    field_simp
    linarith
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have u := at_ap_upper hm zero_lt_one hd n
  rw [Nat.cast_one,div_one] at u
  have v : 2*(count m d n:ℝ) ≤ (F (Icc 1 n):ℝ)+m+1 := by
    exact_mod_cast (u.trans (Nat.add_le_add_right (up n) _))
  unfold core rate
  field_simp
  linarith

def integral (x : ℝ) := ∃ m : ℕ, 0 < m ∧ x = m

theorem nonintegral {x d : ℝ} (hx : 0 < x) (hd : 0 < d) (h : ¬integral x) :
    3/8 ≤ liminf (rate x d) atTop := by
  by_cases ir : ∀ r : ℚ, x ≠ r
  · rw [(half hx hd ir).liminf_eq]
    norm_num
  push Not at ir
  obtain ⟨r,rfl⟩ := ir
  have p := Rat.num_pos.mpr (Rat.cast_pos.mp hx)
  have a := Int.natAbs_pos.mpr p.ne'
  have eq : (r:ℝ) = (r.num.natAbs:ℝ)/r.den := by
    rw [Rat.cast_def,← Int.cast_natCast (R := ℝ) r.num.natAbs,Int.natAbs_of_nonneg p.le]
  have b : 1 < r.den := by
    by_contra! u
    have v := r.den_pos
    have z : r.den = 1 := by omega
    exact h ⟨_,a,by rw [eq,z,Nat.cast_one,div_one]⟩
  rw [eq]
  exact (denominator_gap a b r.reduced hd).1

theorem minimizers {v d : ℝ} (hv : 0 < v) (hd : 0 < d) :
    (liminf (Source.ratio v d) atTop = sInf Source.values ↔
      ∃ m : ℕ, 0 < m ∧ v = m*d) ∧
    ((¬∃ m : ℕ, 0 < m ∧ v = m*d) → 3/8 ≤ liminf (Source.ratio v d) atTop) := by
  have e : integral (v/d) ↔ ∃ m : ℕ, 0 < m ∧ v = m*d :=
    exists_congr fun _ => and_congr_right fun _ => div_eq_iff hd.ne'
  rw [Source.ratio_eq hd,Source.all_values,← e]
  have u := nonintegral (div_pos hv hd) hd
  refine ⟨⟨?_,?_⟩,u⟩
  · intro g
    by_contra z
    have r := u z
    rw [g] at r
    change 3/8 ≤ C₁ at r
    linarith [OddCover.upper]
  rintro ⟨m,p,s⟩
  rw [s]
  exact (integer_limit p hd).liminf_eq

end
end First.Spectrum
