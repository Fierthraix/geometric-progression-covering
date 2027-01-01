import UnitPeriod

namespace First.Spectrum
open Finset Progress ReverseCover

def safe (b n : ℕ) := ∀ m > b, m.Coprime b → ¬m^2 ∣ n

theorem no_three {b x y z i j k : ℕ} {u q : ℝ}
    (px : 0 < x) (cx : x.Coprime b) (ey : y ≡ x [MOD b]) (ez : z ≡ x [MOD b])
    (sz : safe b z) (hq : 1 < q) (l : i < j) (r : j < k)
    (ex : u*q^i = x) (fy : u*q^j = y) (gz : u*q^k = z) : False := by
  have yd : (x:ℝ)*q^(j-i) = y := by rw [← ex,mul_assoc,← pow_add,Nat.add_sub_of_le l.le,fy]
  have zd : (x:ℝ)*q^(k-i) = z := by rw [← ex,mul_assoc,← pow_add,Nat.add_sub_of_le (l.trans r).le,gz]
  have py : 0 < y := by
    have : (0:ℝ) < y := by rw [← yd]; have := zero_lt_one.trans hq; positivity
    exact_mod_cast this
  have h : UnitFrac b (q^(j-i)) :=
    ⟨y,x,py,px,ey.gcd_eq.trans cx.gcd_eq_one,cx,ey,by rwa [mul_comm]⟩
  obtain ⟨P,Q,pq,g,c,m,d,pd,w⟩ := period hq px cx ⟨j-i,Nat.sub_pos_of_lt l,h⟩
  have pb : b < P := by
    have dv := (Nat.modEq_iff_dvd' g.le).mp m.symm
    have a := Nat.le_of_dvd (Nat.sub_pos_of_lt g) dv
    omega
  have dy := (w y (j-i) ey yd).1
  obtain ⟨dz,t⟩ := w z (k-i) ez zd
  have a := Nat.le_of_dvd (Nat.sub_pos_of_lt l) dy
  have e : 2 ≤ (k-i)/d := by
    have v := Nat.mul_div_cancel' dz
    generalize (k-i)/d = w at v ⊢
    by_contra! h0
    rcases show w = 0 ∨ w = 1 by omega with h0|h0 <;> rw [h0] at v <;> simp at v <;> omega
  exact sz P pb c ((pow_dvd_pow _ e).trans t)

theorem small_line {a b : ℕ} {u q : ℝ} {S : Targets}
    (h : ∀ x ∈ S, 0 < x ∧ x.Coprime b ∧ x ≡ a [MOD b] ∧ safe b x)
    (hq : 1 < q) (g : On S u q) : S.card ≤ 2 := by
  by_contra! r
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz⟩ := two_lt_card.mp r
  obtain ⟨i,ei⟩ := g x hx
  obtain ⟨j,ej⟩ := g y hy
  obtain ⟨k,ek⟩ := g z hz
  have ij : i ≠ j := by rintro rfl; exact xy (by exact_mod_cast ei.symm.trans ej)
  have ik : i ≠ k := by rintro rfl; exact xz (by exact_mod_cast ei.symm.trans ek)
  have jk : j ≠ k := by rintro rfl; exact yz (by exact_mod_cast ej.symm.trans ek)
  have bad {x y z i j k : ℕ} (ax : x ∈ S) (ay : y ∈ S) (az : z ∈ S)
      (l : i < j) (m : j < k) (ei : u*q^i = x) (ej : u*q^j = y) (ek : u*q^k = z) : False :=
    no_three (h x ax).1 (h x ax).2.1 ((h y ay).2.2.1.trans (h x ax).2.2.1.symm)
      ((h z az).2.2.1.trans (h x ax).2.2.1.symm) (h z az).2.2.2 hq l m ei ej ek
  rcases lt_or_gt_of_ne ij with l|l
  · rcases lt_or_gt_of_ne jk with v|v
    · exact bad hx hy hz l v ei ej ek
    rcases lt_or_gt_of_ne ik with w|w
    · exact bad hx hz hy w v ei ek ej
    exact bad hz hx hy w l ek ei ej
  rcases lt_or_gt_of_ne ik with w|w
  · exact bad hy hx hz l w ej ei ek
  rcases lt_or_gt_of_ne jk with v|v
  · exact bad hy hz hx v w ej ek ei
  exact bad hz hy hx v l ek ej ei

theorem cost_safe {a b : ℕ} {S : Targets}
    (h : ∀ x ∈ S, 0 < x ∧ x.Coprime b ∧ x ≡ a [MOD b] ∧ safe b x) : S.card ≤ F S := by
  suffices ∀ (T : Targets) (n : ℕ), Plan T n → T.card ≤ n ∨ ¬T ⊆ S from
    (this S (F S) (best S)).resolve_right (not_not.mpr Subset.rfl)
  intro T n f
  induction f with
  | points T => exact Or.inl le_rfl
  | @line T u q _ hq g =>
    exact or_iff_not_imp_right.mpr fun s => small_line (fun x hx => h x (of_not_not s hx)) hq g
  | @join T U n m _ _ x y =>
    apply or_iff_not_imp_right.mpr
    intro ns
    have sub := of_not_not ns
    exact (card_union_le _ _).trans (Nat.add_le_add
      (x.resolve_right (not_not.mpr (subset_union_left.trans sub)))
      (y.resolve_right (not_not.mpr (subset_union_right.trans sub))))

end First.Spectrum
