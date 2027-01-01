import LiftClass
namespace First
open Finset ReverseCover Progress
noncomputable section
open scoped Classical

def ap (a b n : ℕ) := (range n).image (fun i => a+b*i)
def overhead (Y a b : ℕ) := (a+1)*modulus Y b*modulus Y b

variable {Y a b n : ℕ}

theorem member_ap {x : ℕ} (ha : 0 < a) (l : a ≤ x) (u : x ≤ b*n)
    (e : x ≡ a [MOD b]) : x ∈ ap a b n := by
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' l).mp e.symm
  have g : a+b*j = x := by omega
  have s : b*j < b*n := by omega
  exact mem_image.mpr ⟨j,mem_range.mpr (Nat.lt_of_mul_lt_mul_left s),g⟩

theorem code_transfer (hY : 0 < Y) (ha : 0 < a) (hb : 0 < b) (co : a.Coprime b)
    (c : Code (modulus Y b) a b) (A : Targets)
    (reg : ∀ x ∈ A, regular (modulus Y b) x)
    (pos : ∀ x ∈ A, 0 < x)
    (ret : ∀ x ∈ A, Retained Y (c.lift x))
    (inap : ∀ x ∈ A, c.lift x ∈ ap a b n) : F A ≤ F (ap a b n) := by
  have hm := modpos Y b
  have cm := modcop Y b
  have inj : Set.InjOn c.lift ↑A := fun _ hx _ hy =>
    c.inject hm hb cm (reg _ hx) (reg _ hy)
  apply transport c.lift inj inap
  intro S ss u q hu hq onS
  rcases le_or_gt S.card 2 with z|sz
  · exact (trivialF _).trans z
  have r (z) (hz : z ∈ S.image c.lift) : Retained Y z := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact ret x (ss hx)
  have g (z) (hz : z ∈ S.image c.lift) : (z:ℝ) ∈ GP u q := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact onS _ hx
  have cd : 2 < (S.image c.lift).card := by
    rw [card_image_of_injOn (inj.mono (show (↑S:Set ℕ) ⊆ ↑A from ss))]
    exact sz
  obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0 < S.card)
  have pz := pos _ (ss hz)
  have e (x) (hx : x ∈ S) : c.next x = c.next z := by
    rw [← c.read hm cm (reg x (ss hx)),← c.read hm cm (reg z (ss hz))]
    exact rough_eq hY (ha.trans_le (c.low hm hb _)) (ha.trans_le (c.low hm hb _))
      (c.cop co _) (c.cop co _) (by unfold regular; rw [c.read hm cm (reg _ (ss hx))]; exact c.next_cop cm (reg _ (ss hx)))
      (by unfold regular; rw [c.read hm cm (reg _ (ss hz))]; exact c.next_cop cm (reg _ (ss hz)))
      (confined _ r g cd _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hz))
  have p : (0:ℝ) < part (modulus Y b) z := by exact_mod_cast partpos _ pz
  have v : (0:ℝ) < c.next z := by exact_mod_cast c.next_pos hb pz
  refine shrinkLine (div_pos p v) hu hq ?_ onS
  intro x hx
  have pt := c.read_inj hb cm (e x hx)
  have w : x * c.next z = part (modulus Y b) z * c.lift x := by
    unfold Code.lift
    rw [e x hx,← pt,mul_left_comm (part _ x),decomp,mul_comm]
  rw [div_mul_eq_mul_div]
  exact (eq_div_iff v.ne').mpr (by exact_mod_cast w)

theorem comparison (hY : 0 < Y) (ha : 0 < a) (hb : 0 < b) (co : a.Coprime b) (n : ℕ) :
    F (Icc 1 n) ≤ F (ap a b n) + (largeLoss Y (b*n)).card +
      (smallLoss Y b n).card + overhead Y a b := by
  let M := modulus Y b
  let K := overhead Y a b
  have hm := modpos Y b
  have cm := modcop Y b
  obtain ⟨j,hj⟩ := choose_digit hm hb cm a
  let c : Code M a b := ⟨j,hj⟩
  let R := (represented M n).filter fun x => x+K ≤ n
  let S := R.filter fun x => Retained Y (c.lift x)
  let D := R.filter fun x => ¬Retained Y (c.lift x)
  have reg (x) (hx : x ∈ R) : regular M x :=
    (mem_filter.mp (mem_filter.mp hx).1).2
  have px (x) (hx : x ∈ R) : 0 < x :=
    (mem_Icc.mp (mem_filter.mp (mem_filter.mp hx).1).1).1
  have ux (x) (hx : x ∈ R) : c.lift x ≤ b*n :=
    (c.high hm x).trans (Nat.mul_le_mul_left _ (mem_filter.mp hx).2)
  have f : F S ≤ F (ap a b n) :=
    code_transfer hY ha hb co c S
      (fun x hx => reg x (mem_filter.mp hx).1) (fun x hx => px x (mem_filter.mp hx).1)
      (fun _ hx => (mem_filter.mp hx).2)
      (fun x hx => member_ap ha (c.low hm hb _) (ux x (mem_filter.mp hx).1) (c.residue x))
  have de : D.card ≤ (largeLoss Y (b*n)).card := by
    have inj : Set.InjOn c.lift ↑D := fun _ hx _ hy => c.inject hm hb cm
      (reg _ (mem_filter.mp hx).1) (reg _ (mem_filter.mp hy).1)
    rw [← card_image_of_injOn inj]
    apply card_le_card
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨h,v⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨ha.trans_le (c.low hm hb _),ux x h⟩,v⟩
  have r1 : R ⊆ S ∪ D := by
    intro x hx
    by_cases h : Retained Y (c.lift x)
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hx,h⟩)
  have r2 : represented M n ⊆ R ∪ Ioc (n-K) n := by
    intro x hx
    by_cases h : x+K ≤ n
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)
    have ⟨_,_⟩ := mem_Icc.mp (mem_filter.mp hx).1
    exact mem_union_right _ (mem_Ioc.mpr (by omega))
  have r3 : Icc 1 n ⊆ represented M n ∪ smallLoss Y b n := by
    intro x hx
    by_cases h : regular M x
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hx,h⟩)
  have u := union_le r1
  have v := union_le r2
  rw [Nat.card_Ioc] at v
  have w := union_le r3
  change F (Icc 1 n) ≤ _ + K
  omega

end
end First
