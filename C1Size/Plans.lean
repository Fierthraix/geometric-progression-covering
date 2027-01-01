import ShiftCover

/-! Geometric progressions cost two units and individual targets cost one unit. -/
namespace First
open Progress Finset
noncomputable section

abbrev Targets := Finset ℕ
abbrev Family := Finset (ℝ × ℝ)
def On (A : Targets) (u q : ℝ) := ∀ x ∈ A, (x:ℝ) ∈ GP u q

inductive Plan : Targets → ℕ → Prop
  | points (A : Targets) : Plan A A.card
  | line {A : Targets} {u q : ℝ} (hu : 0 < u) (hq : 1 < q) (h : On A u q) : Plan A 2
  | join {A B : Targets} {m n : ℕ} : Plan A m → Plan B n → Plan (A ∪ B) (m+n)

def F (A : Targets) := sInf {n | Plan A n}

theorem best (A) : Plan A (F A) := Nat.sInf_mem (s := {n | Plan A n}) ⟨_,Plan.points A⟩
theorem cheap {A n} (h : Plan A n) : F A ≤ n := Nat.sInf_le (s := {n | Plan A n}) h
theorem trivialF (A) : F A ≤ A.card := cheap (.points A)
@[simp] theorem emptyF : F ∅ = 0 := Nat.eq_zero_of_le_zero (trivialF ∅)
theorem sub (A B) : F (A ∪ B) ≤ F A + F B := cheap (.join (best A) (best B))

theorem mono {A B} (h : A ⊆ B) : F A ≤ F B := by
  suffices ∀ S n, Plan S n → ∀ T, T ⊆ S → F T ≤ n from this B _ (best B) A h
  intro S n p
  induction p with
  | points S => exact fun T t => (trivialF T).trans (card_le_card t)
  | line u q g => exact fun _ t => cheap (.line u q (fun x hx => g x (t hx)))
  | @join S T m n _ _ ih jh =>
    intro U hu
    have e : U = U ∩ S ∪ U ∩ T := by
      ext x
      simp only [mem_union,mem_inter]
      have hh : x ∈ U → x ∈ S ∨ x ∈ T := fun hx => mem_union.mp (hu hx)
      tauto
    rw [e]
    exact (sub _ _).trans (Nat.add_le_add (ih _ inter_subset_right) (jh _ inter_subset_right))

theorem union_le {A B C} (h : A ⊆ B ∪ C) : F A ≤ F B+C.card :=
  (mono h).trans ((sub _ _).trans (Nat.add_le_add_left (trivialF C) _))

theorem multi {α : Type} (I : Finset α) (f : α → Targets) : F (I.biUnion f) ≤ ∑ t ∈ I, F (f t) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a I ha ih =>
    rw [biUnion_insert,sum_insert ha]
    exact (sub _ _).trans (Nat.add_le_add_left ih _)

def Good (P : Family) := ∀ p ∈ P, 0 < p.1 ∧ 1 < p.2
def Hit (P : Family) (x : ℕ) := ∃ p ∈ P, (x:ℝ) ∈ GP p.1 p.2

theorem merge {P Q : Family} (h : Good P) (k : Good Q) : Good (P ∪ Q) := by
  intro p hp
  exact (mem_union.mp hp).elim (h p) (k p)

theorem use_left {P Q : Family} {x} (h : Hit P x) : Hit (P ∪ Q) x := by
  obtain ⟨p,hp,g⟩ := h
  exact ⟨p,mem_union_left _ hp,g⟩

theorem use_right {P Q : Family} {x} (h : Hit Q x) : Hit (P ∪ Q) x := by
  obtain ⟨p,hp,g⟩ := h
  exact ⟨p,mem_union_right _ hp,g⟩

theorem unpack {A n} (h : Plan A n) :
    ∃ (P : Family) (R : Targets), Good P ∧ R ⊆ A ∧ 2*P.card + R.card ≤ n ∧
      ∀ x ∈ A, Hit P x ∨ x ∈ R := by
  classical
  induction h with
  | points A => exact ⟨∅,A,by simp [Good],Subset.rfl,by simp,fun _ hx => .inr hx⟩
  | @line A u q hu hq g =>
    refine ⟨{(u,q)},∅,by simp [Good,hu,hq],empty_subset _,by simp,?_⟩
    exact fun x hx => .inl ⟨(u,q),mem_singleton_self _,g x hx⟩
  | @join S T m n _ _ ih jh =>
    obtain ⟨P,R,hp,hr,u,a⟩ := ih
    obtain ⟨Q,W,hq,hw,v,b⟩ := jh
    refine ⟨P∪Q,R∪W,merge hp hq,union_subset_union hr hw,?_,?_⟩
    · have := card_union_le P Q
      have := card_union_le R W
      omega
    · intro x hx
      rcases mem_union.mp hx with l|r
      · exact (a x l).imp use_left (mem_union_left _)
      · exact (b x r).imp use_right (mem_union_right _)

theorem two {x y : ℕ} (hx : 0 < x) (hy : x ≤ y) :
    ∃ p : ℝ × ℝ, (0 < p.1 ∧ 1 < p.2) ∧ (x:ℝ) ∈ GP p.1 p.2 ∧ (y:ℝ) ∈ GP p.1 p.2 := by
  have pos : (0:ℝ) < x := by exact_mod_cast hx
  rcases hy.eq_or_lt with rfl | lt
  · exact ⟨(x,2),⟨pos,by norm_num⟩,⟨0,by simp⟩,⟨0,by simp⟩⟩
  exact ⟨(x,(y:ℝ)/x),⟨pos,(one_lt_div pos).mpr (by exact_mod_cast lt)⟩,
    ⟨0,by simp⟩,⟨1,by simp [mul_div_cancel₀ _ pos.ne']⟩⟩

theorem pair (R : Targets) (h : ∀ x ∈ R, 0 < x) :
    ∃ P, Good P ∧ 2*P.card ≤ R.card+1 ∧ ∀ x ∈ R, Hit P x := by
  classical
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    rcases R.eq_empty_or_nonempty with rfl|⟨x,hx⟩
    · exact ⟨∅,by simp [Good],by simp,by simp⟩
    rcases (R.erase x).eq_empty_or_nonempty with e|⟨y,hy⟩
    · obtain ⟨p,g,t,_⟩ := two (h x hx) le_rfl
      refine ⟨{p},by simpa [Good],by rw [card_singleton]; have := card_pos.mpr ⟨x,hx⟩; omega,?_⟩
      intro z hz
      have eq : z = x := by
        by_contra! ne
        have u := mem_erase.mpr ⟨ne,hz⟩
        simp [e] at u
      exact ⟨p,mem_singleton_self _,eq.symm ▸ t⟩
    have sy := erase_ssubset hy
    have st := ssubset_trans sy (erase_ssubset hx)
    obtain ⟨P,g,v,k⟩ := ih _ st (fun z hz => h z (st.1 hz))
    have py := h y (mem_erase.mp hy).2
    have ex : ∃ p : ℝ × ℝ, (0 < p.1 ∧ 1 < p.2) ∧ (x:ℝ) ∈ GP p.1 p.2 ∧ (y:ℝ) ∈ GP p.1 p.2 := by
      rcases le_total x y with l|l
      · exact two (h x hx) l
      obtain ⟨p,hp,a,b⟩ := two py l
      exact ⟨p,hp,b,a⟩
    obtain ⟨p,hp,a,b⟩ := ex
    refine ⟨insert p P,by simp [Good,hp]; exact fun i j h => g (i,j) h,?_,?_⟩
    · rw [card_erase_of_mem hy,card_erase_of_mem hx] at v
      have := card_insert_le p P
      have := card_pos.mpr ⟨y,hy⟩
      rw [card_erase_of_mem hx] at this
      omega
    · intro z hz
      by_cases u : z = x
      · exact ⟨p,mem_insert_self ..,u.symm ▸ a⟩
      by_cases t : z = y
      · exact ⟨p,mem_insert_self ..,t.symm ▸ b⟩
      obtain ⟨q,qm,w⟩ := k z (mem_erase.mpr ⟨t,mem_erase.mpr ⟨u,hz⟩⟩)
      exact ⟨q,mem_insert_of_mem qm,w⟩

theorem physical (A) (h : ∀ x ∈ A, 0 < x) :
    ∃ P, Good P ∧ 2*P.card ≤ F A + 1 ∧ ∀ x ∈ A, Hit P x := by
  obtain ⟨P,R,g,s,u,t⟩ := unpack (best A)
  obtain ⟨Q,f,v,w⟩ := pair R (fun x hx => h _ (s hx))
  exact ⟨P∪Q,merge g f,by have := card_union_le P Q; omega,
    fun x hx => (t x hx).elim use_left (fun z => use_right (w x z))⟩

theorem cover {P A} (g : Good P) (h : ∀ x ∈ A, Hit P x) : F A ≤ 2*P.card := by
  classical
  let f := fun p : ℝ × ℝ => A.filter fun x : ℕ => (x:ℝ) ∈ GP p.1 p.2
  have s : A ⊆ P.biUnion f := by
    intro x hx
    obtain ⟨p,hp,v⟩ := h x hx
    exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hx,v⟩⟩
  have l (p) (hp : p ∈ P) : F (f p) ≤ 2 :=
    cheap (.line (g p hp).1 (g p hp).2 fun _ hx => (mem_filter.mp hx).2)
  exact (mono s).trans ((multi P f).trans ((sum_le_sum l).trans (by simp [mul_comm])))

end
end First
