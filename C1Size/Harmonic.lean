import AtomCube
namespace First.Tiles
open Finset First.Compact

def clean (A B : Targets) := A.filter (fun x => ∀ b ∈ B, ¬b ∣ x)
def Down (A : Targets) := ∀ x ∈ A, ∀ y : ℕ, y ∣ x → y ∈ A
def factor (b : ℕ) : ℚ := 1 - 1/(b:ℚ)
def rho (A : Targets) := ∏ b ∈ A, factor b

theorem rec_nonneg (A : Targets) : 0 ≤ recip A := sum_nonneg (fun i _ => by positivity)

theorem factor_nonneg {b : ℕ} (h : 0 < b) : 0 ≤ factor b := by
  have p : (1:ℚ) ≤ b := by exact_mod_cast h
  exact sub_nonneg.mpr ((one_div_le_one_div_of_le zero_lt_one p).trans_eq (by norm_num))

theorem rho_nonneg {B : Targets} (h : ∀ x ∈ B, 0 < x) : 0 ≤ rho B :=
  prod_nonneg (fun x hx => factor_nonneg (h x hx))

theorem clean_down {A : Targets} (d : Down A) (B : Targets) : Down (clean A B) := by
  intro x hx y dv
  obtain ⟨m,n⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨d _ m _ dv,fun b hb l => n b hb (l.trans dv)⟩

theorem clean_one {A : Targets} (d : Down A) {b : ℕ} (p : 0 < b) :
    factor b * recip A ≤ recip (A.filter fun x => ¬b ∣ x) := by
  have inj : Function.Injective (b*·) := fun _ _ h => mul_left_cancel₀ p.ne' h
  have sub : (A.filter fun x => b ∣ x) ⊆ A.image (b*·) := by
    intro x hx
    obtain ⟨h,r⟩ := mem_filter.mp hx
    exact mem_image.mpr ⟨x/b,d _ h _ (Nat.div_dvd_of_dvd r),Nat.mul_div_cancel' r⟩
  have e : recip (A.image (b*·)) = 1/b * recip A := by
    rw [recip,recip,sum_image inj.injOn,mul_sum]
    exact sum_congr rfl (fun x _ => by rw [Nat.cast_mul,div_mul_div_comm,one_mul])
  have a : recip (A.filter fun x => b ∣ x) ≤ 1/b * recip A := by
    rw [← e]
    exact sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
  have r : recip (A.filter fun x => b ∣ x) + recip (A.filter fun x => ¬b ∣ x) = recip A :=
    sum_filter_add_sum_filter_not _ _ _
  unfold factor
  linarith

theorem clean_many {A B : Targets} (d : Down A) (p : ∀ b ∈ B, 0 < b) :
    rho B * recip A ≤ recip (clean A B) := by
  induction B using Finset.induction_on with
  | empty => simp [rho,clean]
  | @insert b B n ih =>
    have pb := p b (mem_insert_self _ _)
    have w : clean A (insert b B) = (clean A B).filter (fun x => ¬b ∣ x) := by
      ext x
      simp only [clean,mem_filter,forall_mem_insert]
      tauto
    rw [w,rho,prod_insert n,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih (fun i hi => p i (mem_insert_of_mem hi)))
      (factor_nonneg pb)).trans (clean_one (clean_down d B) pb)

theorem product_subset {A B : Targets} (s : A ⊆ B) {f : ℕ → ℚ}
    (b : ∀ i ∈ B, 0 ≤ f i ∧ f i ≤ 1) : (∏ i ∈ B, f i) ≤ ∏ i ∈ A, f i := by
  have aux {T : Targets} (m : T ⊆ B) : (∏ i ∈ T, f i) ≤ 1 := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert i T n ih =>
      have v := b _ (m (mem_insert_self _ _))
      rw [prod_insert n]
      exact (mul_le_of_le_one_right v.1 (ih ((subset_insert i T).trans m))).trans v.2
  rw [← prod_sdiff s]
  exact mul_le_of_le_one_left (prod_nonneg (fun i hi => (b _ (s hi)).1)) (aux sdiff_subset)

theorem telescoping (Y : ℕ) (h : 0 < Y) {n : ℕ} (l : Y ≤ n) :
    rho (Ioc Y n) = (Y:ℚ)/n := by
  induction n, l using Nat.le_induction with
  | base => simp [rho,h.ne']
  | succ n l ih =>
    have p := h.trans_le l
    unfold rho at *
    rw [prod_Ioc_succ_top l,ih,factor,Nat.cast_succ]
    field_simp
    ring

theorem band_weight {Y : ℕ} (h : 0 < Y) : 1/4 ≤ rho (Pairs.band Y) := by
  have s : Pairs.band Y ⊆ Ioc Y (4*Y) := filter_subset _ _
  have t := telescoping Y h (show Y ≤ 4*Y by omega)
  have e : rho (Ioc Y (4*Y)) = 1/4 := by
    rw [t,Nat.cast_mul,Nat.cast_ofNat]
    field_simp
  rw [← e]
  exact product_subset s (fun i hi => ⟨factor_nonneg (h.trans (mem_Ioc.mp hi).1),
    sub_le_self _ (by positivity)⟩)

theorem square_telescoping {n : ℕ} (h : 0 < n) :
    (∏ i ∈ Ioc 1 n, (1-1/(i:ℚ)^2)) = ((n:ℚ)+1)/(2*n) := by
  induction n, h using Nat.le_induction with
  | base => norm_num
  | succ n l ih =>
    rw [prod_Ioc_succ_top l,ih,Nat.cast_succ]
    field_simp
    ring

theorem atoms_density {S : Targets} (t : Tile S) : 1/2 ≤ rho (atoms S)*recip S := by
  let N := (atoms S).sup id + 1
  have p : 0 < N := Nat.succ_pos _
  have sub : atoms S ⊆ Ioc 1 N := fun m hm =>
    mem_Ioc.mpr ⟨atom_gt hm,(le_sup (f:=id) hm).trans (Nat.le_succ _)⟩
  have g : (1:ℚ)/2 ≤ ∏ i ∈ Ioc 1 N, (1-1/(i:ℚ)^2) := by
    rw [square_telescoping p]
    field_simp
    linarith
  have b : ∀ i ∈ Ioc 1 N, 0 ≤ 1-1/(i:ℚ)^2 ∧ 1-1/(i:ℚ)^2 ≤ 1 := by
    intro i hi
    have x : (1:ℚ) < i := by exact_mod_cast (mem_Ioc.mp hi).1
    exact ⟨sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (by nlinarith)),sub_le_self _ (by positivity)⟩
  refine (g.trans (product_subset sub b)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (atom_weight t)
    (rho_nonneg (fun i hi => t.1 _ (atom_mem hi))))
  rw [rho,← prod_mul_distrib]
  exact le_of_eq (prod_congr rfl (fun i _ => by unfold factor; ring))

end First.Tiles

