import Finite
/-! Direct first-term/step formulation and the zero-start boundary. -/
namespace First.Source
open Filter Topology ReverseCover
noncomputable section

def covers (v d : ℝ) (n : ℕ) (S : Family) : Prop :=
  (∀ p ∈ S, 0 < p.1 ∧ 1 < p.2) ∧
    ∀ i : ℕ, i < n → ∃ p ∈ S, ∃ j : ℕ, p.1 * p.2^j = v + d*i

def feasible (v d : ℝ) := ∀ n : ℕ, ∃ S, covers v d n S

def size (v d : ℝ) (n : ℕ) := sInf {k : ℕ | ∃ S, covers v d n S ∧ S.card = k}

def ratio (v d : ℝ) (n : ℕ) : ℝ := (size v d n:ℝ)/n

def values := {r : ℝ | ∃ v d : ℝ, 0 ≤ v ∧ 0 < d ∧ feasible v d ∧
  liminf (ratio v d) atTop = r}

theorem normalize {v d : ℝ} (hd : 0 < d) (n : ℕ) (S : Family) :
    covers v d n S ↔ Covers (v/d) d n S := by
  unfold covers Covers
  have eq (i : ℕ) : d*(v/d+i) = v+d*i := by rw [mul_add,mul_div_cancel₀ _ hd.ne']
  simp only [eq,Progress.GP,Set.mem_range]

theorem zero {d : ℝ} {n : ℕ} (hn : 0 < n) (S : Family) : ¬covers 0 d n S := by
  intro h
  obtain ⟨p,hp,j,e⟩ := h.2 0 hn
  obtain ⟨a,b⟩ := h.1 p hp
  have t := mul_pos a (pow_pos (zero_lt_one.trans b) j)
  rw [e] at t
  simp at t

theorem positive {v d : ℝ} (hv : 0 ≤ v) (hd : 0 < d) : feasible v d ↔ 0 < v := by
  constructor
  · intro g
    obtain ⟨S,h⟩ := g 1
    exact hv.lt_of_ne (by rintro rfl; exact zero zero_lt_one S h)
  · intro p n
    obtain ⟨S,h,_⟩ := paired (div_pos p hd) hd n
    exact ⟨S,(normalize hd _ _).mpr h⟩

theorem exact_size {v d : ℝ} (hv : 0 < v) (hd : 0 < d) {n : ℕ} (hn : 0 < n) :
    0 < size v d n ∧ ∃ S, covers v d n S ∧ S.card = size v d n ∧
      ∀ T, covers v d n T → S.card ≤ T.card := by
  obtain ⟨P,hp⟩ := (positive hv.le hd).mpr hv n
  obtain ⟨S,hS,e⟩ : ∃ S, covers v d n S ∧ S.card = size v d n :=
    Nat.sInf_mem (s := {k | ∃ S, covers v d n S ∧ S.card = k}) ⟨P.card,P,hp,rfl⟩
  obtain ⟨p,h,_⟩ := hS.2 0 hn
  refine ⟨e ▸ Finset.card_pos.mpr ⟨p,h⟩,S,hS,e,fun T ht => ?_⟩
  rw [e]
  exact Nat.sInf_le (s := {k | ∃ S, covers v d n S ∧ S.card = k}) ⟨T,ht,rfl⟩

theorem ratio_eq {v d : ℝ} (hd : 0 < d) : ratio v d = rate (v/d) d := by
  funext n
  simp only [ratio,rate,size,count,normalize hd]

theorem all_values : values = Rates := by
  ext r
  constructor
  · rintro ⟨v,d,hv,hd,h,g⟩
    rw [ratio_eq hd] at g
    exact ⟨v/d,d,div_pos ((positive hv hd).mp h) hd,hd,g⟩
  · rintro ⟨x,d,hx,hd,g⟩
    have v := mul_pos hx hd
    exact ⟨x*d,d,v.le,hd,(positive v.le hd).mpr v,by rw [ratio_eq hd,mul_div_cancel_right₀ _ hd.ne']; exact g⟩

/-- Sanna, page 2. Nonnegative arithmetic starts with finite covers and positive
steps, and positive real geometric starts with ratios strictly greater than 1. -/
theorem evaluation :
    IsLeast values (sInf values) ∧
    Tendsto (ratio 1 1) atTop (𝓝 (sInf values)) ∧
    Tendsto (fun Y => (approxC Y:ℝ)) atTop (𝓝 (sInf values)) ∧
    ∀ Y : ℕ, 0 < Y → |sInf values - (approxC Y:ℝ)| ≤ 1/(2*(Y:ℝ)) := by
  rw [all_values,ratio_eq zero_lt_one,div_one]
  exact first_constant

end
end First.Source
