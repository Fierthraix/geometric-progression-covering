import Tail
namespace First.Spectrum
open Finset Progress ReverseCover Filter Topology
noncomputable section
open scoped Classical

def hits (a b n c : ℕ) := (range n).filter fun i => c ∣ a+b*i

def lost (a b n : ℕ) := (range n).filter fun i => ¬safe b (a+b*i)

theorem hits_bound {b c : ℕ} (co : c.Coprime b) (a n : ℕ) :
    (hits a b n c).card ≤ n/c+1 := by
  suffices (hits a b n c).card ≤ (range (n/c+1)).card by simpa using this
  apply card_le_card_of_injOn (fun i => i/c)
  · intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp (mem_filter.mp hi).1).le))
  intro i hi j hj e
  have x := Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp hi).2
  have y := Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp hj).2
  have r : i ≡ j [MOD c] := Nat.ModEq.cancel_left_of_coprime co.gcd_eq_one
    (Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) (x.trans y.symm))
  change i/c = j/c at e
  exact (Nat.mod_add_div i c).symm.trans (by rw [e,show i%c = j%c from r,Nat.mod_add_div])

theorem loss_bound {a b : ℕ} (p : 0 < a) (n : ℕ) :
    ((lost a b n).card:ℝ) ≤ n*squares b (a+b*n).sqrt + (a+b*n).sqrt := by
  let M := (a+b*n).sqrt
  let D := roots b M
  have s : lost a b n ⊆ D.biUnion (fun d => hits a b n (d^2)) := by
    intro i hi
    obtain ⟨r,w⟩ := mem_filter.mp hi
    unfold safe at w
    push Not at w
    obtain ⟨d,g,c,v⟩ := w
    have l := (Nat.le_of_dvd (show 0 < a+b*i by omega) v).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (mem_range.mp r).le) _)
    rw [sq] at l
    exact mem_biUnion.mpr ⟨d,mem_filter.mpr ⟨mem_Ioc.mpr ⟨g,Nat.le_sqrt.mpr l⟩,c⟩,
      mem_filter.mpr ⟨r,v⟩⟩
  have f (d) (hd : d ∈ D) : ((hits a b n (d^2)).card:ℝ) ≤ (n:ℝ)*(1/(d:ℝ)^2)+1 := by
    obtain ⟨m,c⟩ := mem_filter.mp hd
    have q := Nat.zero_lt_of_lt (mem_Ioc.mp m).1
    have u := hits_bound (c.pow_left 2) a n
    have t : (↑(n/d^2):ℝ)*(d:ℝ)^2 ≤ n := by exact_mod_cast Nat.div_mul_le_self n (d^2)
    apply (show ((hits a b n (d^2)).card:ℝ) ≤ ↑(n/d^2:ℕ) + (1:ℝ) by exact_mod_cast u).trans
    rw [← mul_div_assoc,mul_one]
    exact add_le_add (le_div_iff₀ (by positivity) |>.mpr t) le_rfl
  have v : D.card ≤ M := (card_filter_le _ _).trans (by simp [Nat.card_Ioc,M])
  have u := (card_le_card s).trans card_biUnion_le
  refine (Nat.cast_le.mpr u).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum f).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one]
  exact add_le_add le_rfl (Nat.cast_le.mpr v)

theorem ap_lower {a b : ℕ} {d : ℝ} (pa : 0 < a) (pb : 0 < b) (co : a.Coprime b)
    (hd : 0 < d) (n : ℕ) :
    n ≤ 2*count ((a:ℝ)/b) d n + (lost a b n).card := by
  let A := (range n).filter (fun i => safe b (a+b*i))
  let S := A.image (fun i => a+b*i)
  have inj : Function.Injective (fun i => a+b*i) :=
    fun i j e => mul_left_cancel₀ pb.ne' (Nat.add_left_cancel e)
  have e : S.card + (lost a b n).card = n := by
    rw [show S.card = A.card from card_image_of_injective _ inj]
    exact (card_filter_add_card_filter_not (s:=range n) (fun i => safe b (a+b*i))).trans (card_range n)
  have u : S ⊆ ap a b n := image_subset_image (filter_subset _ _)
  have h (x) (hx : x ∈ S) : 0 < x ∧ x.Coprime b ∧ x ≡ a [MOD b] ∧ safe b x := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have l : a+b*i ≡ a [MOD b] := (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mpr
      (by rw [Nat.add_sub_cancel_left]; exact dvd_mul_right _ _) |>.symm
    exact ⟨by omega,l.gcd_eq.trans co.gcd_eq_one,l,(mem_filter.mp hi).2⟩
  exact e.ge.trans (Nat.add_le_add_right ((cost_safe h).trans ((mono u).trans (at_ap pa pb hd))) _)

end
end First.Spectrum
