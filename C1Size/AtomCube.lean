import FirstGap
namespace First.Tiles
open Finset First.Compact
variable {S A : Targets}

theorem atom_cube (t : Tile S) (s : A ⊆ atoms S) : prim A ∈ S := by
  obtain ⟨R,c⟩ := t.2.2
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl|h
    · simpa [prim] using t.2.1
    have no : prim A ∉ R := by
      intro r
      obtain ⟨m,hm⟩ := h
      obtain ⟨i,pi,b,g⟩ := missing_power t c (s hm)
      have v := ih (A.erase m) (erase_ssubset hm) ((erase_subset _ _).trans s)
      have f : m*prim (A.erase m) = prim A := mul_prod_erase _ (fun i => i) hm
      have e : m^(i+1)*prim (A.erase m) = prim A*m^i := by
        rw [pow_succ,mul_assoc,f,mul_comm]
      have z := (c.2 _ g _ v _ r _ b e).2
      have d := (divides_atom_product t ((erase_subset m A).trans s) (s hm)).mp
        (show m ∣ prim (A.erase m) by rw [z]; exact dvd_pow_self _ pi.ne')
      exact notMem_erase _ _ d
    obtain ⟨r,hr,x,hx,e⟩ := c.1 (prim A) (prim_pos_atoms t s)
    have px := t.1 _ hx
    have d : x ∣ prim A := e ▸ dvd_mul_left x r
    by_cases eq : x = prim A
    · rwa [← eq]
    have gx : 1 < x := by
      by_contra! v
      have : x = 1 := by omega
      rw [this,mul_one] at e
      exact no (e ▸ hr)
    let B := A.filter fun m => m ∣ x
    have sub : B ⊆ A := filter_subset _ _
    have b := atom_subproduct t (sub.trans s) (x:=x) (fun i hi => (mem_filter.mp hi).2)
    have lt : B ⊂ A := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨sub,?_⟩
      intro u
      rw [u] at b
      exact eq (Nat.dvd_antisymm d b)
    have mb := ih B lt (sub.trans s)
    have g : prim (A \ B)*prim B = prim A := prod_sdiff sub
    have z : x = prim B := by
      obtain ⟨y,f⟩ := b
      have py := Nat.pos_of_dvd_of_pos (show y ∣ x by rw [f]; exact dvd_mul_left _ _) px
      have u : r*y = prim (A \ B) := by
        apply mul_right_cancel₀ (t.1 _ mb).ne'
        rw [mul_assoc,mul_comm y,← f,e,g]
      have m : y ∈ R := by
        apply clear_mem t c py
        intro n hn ny
        have dy : n ∣ prim (A \ B) := by rw [← u]; exact ny.trans (dvd_mul_left _ _)
        have v := (divides_atom_product t (sdiff_subset.trans s) hn).mp dy
        exact (mem_sdiff.mp v).2 (mem_filter.mpr ⟨(mem_sdiff.mp v).1,by
          rw [f]; exact ny.trans (dvd_mul_left _ _)⟩)
      exact (c.2 1 (complement_one t c) _ hx y m _ mb (by rw [one_mul,mul_comm y,f])).2
    obtain ⟨m,hm,md⟩ := atom_exists hx gx
    have am := (divides_atom_product t s hm).mp (md.trans d)
    have less : A \ B ⊂ A := (ssubset_iff_of_subset sdiff_subset).mpr
      ⟨m,am,fun v => (mem_sdiff.mp v).2 (mem_filter.mpr ⟨am,md⟩)⟩
    have w := ih _ less (sdiff_subset.trans s)
    have er : r = prim (A \ B) := by
      apply mul_right_cancel₀ px.ne'
      rw [e,z,g]
    have j := overlap t c w (er ▸ hr)
    rw [er,j,one_mul] at e
    exact (eq e).elim

theorem cube_inj (t : Tile S) : Set.InjOn prim ↑(atoms S).powerset := by
  intro B hB C hC e
  have b := mem_powerset.mp hB
  have c := mem_powerset.mp hC
  ext m
  by_cases n : m ∈ atoms S
  · rw [← divides_atom_product t b n,e,divides_atom_product t c n]
  exact iff_of_false (fun h => n (b h)) (fun h => n (c h))

theorem cube_sub (t : Tile S) : (atoms S).powerset.image prim ⊆ S := by
  intro x hx
  obtain ⟨A,hA,rfl⟩ := mem_image.mp hx
  exact atom_cube t (mem_powerset.mp hA)

theorem atom_count (t : Tile S) : 2^(atoms S).card ≤ S.card := by
  have e := card_le_card (cube_sub t)
  rwa [card_image_of_injOn (cube_inj t),card_powerset] at e

theorem atom_weight (t : Tile S) : ∏ m ∈ atoms S, (1+1/(m:ℚ)) ≤ recip S := by
  have e : (∏ m ∈ atoms S, (1+1/(m:ℚ))) = recip ((atoms S).powerset.image prim) := by
    rw [prod_one_add,recip,sum_image (cube_inj t)]
    exact sum_congr rfl (fun A _ => by simp [prim,prod_inv_distrib])
  rw [e]
  exact sum_le_sum_of_subset_of_nonneg (cube_sub t) fun _ _ _ => by positivity

end First.Tiles
