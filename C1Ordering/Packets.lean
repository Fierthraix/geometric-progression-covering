import OddCover
namespace First.OddCover
open Finset ReverseCover Filter Topology

def band (a b : ℕ) := rough 30 (b*30) \ rough 30 (a*30)

theorem card_band (a b : ℕ) (h : a ≤ b) : (band a b).card = b*8-a*8 := by
  have s : rough 30 (a*30) ⊆ rough 30 (b*30) :=
    filter_subset_filter _ (Icc_subset_Icc_right (by omega))
  have v := card_sdiff_add_card_eq_card s
  rw [rough_period,rough_period,phi_count,show Nat.totient 30 = 8 by decide] at v
  unfold band
  omega

theorem band_spec {a b x : ℕ} (h : x ∈ band a b) :
    a*30 < x ∧ x ≤ b*30 ∧ x % 2 = 1 ∧ x % 3 ≠ 0 ∧ x % 5 ≠ 0 := by
  obtain ⟨g,l⟩ := mem_sdiff.mp h
  obtain ⟨m,c⟩ := mem_filter.mp g
  obtain ⟨p,u⟩ := mem_Icc.mp m
  have np : a*30 < x := by
    by_contra! e
    exact l (mem_filter.mpr ⟨mem_Icc.mpr ⟨p,e⟩,c⟩)
  have aux (q : ℕ) (pr : q.Prime) (dv : q ∣ 30) : x % q ≠ 0 := by
    rw [Ne,← Nat.dvd_iff_mod_eq_zero]
    exact pr.coprime_iff_not_dvd.mp (c.of_dvd_right dv).symm
  have t := aux 2 Nat.prime_two (by decide)
  exact ⟨np,u,by omega,aux 3 Nat.prime_three (by decide),aux 5 Nat.prime_five (by decide)⟩

def packet (a b c x : ℕ) : Targets := {a*x,b*x,c*x}

theorem packet_line {a b c : ℕ} (pa : 0 < a) (ab : a < b) (eq : b*b = a*c)
    (x : ℕ) (px : 0 < x) : F (packet a b c x) ≤ 2 := by
  have h : (0:ℝ) < a := by exact_mod_cast pa
  have r : (a:ℝ) < b := by exact_mod_cast ab
  have t : (b:ℝ)*b = a*c := by exact_mod_cast eq
  apply cheap (Plan.line (by positivity : (0:ℝ) < a*x) ((one_lt_div h).mpr r) ?_)
  intro y hy
  simp only [packet,mem_insert,mem_singleton] at hy
  rcases hy with rfl|rfl|rfl
  · exact ⟨0,by simp⟩
  · refine ⟨1,?_⟩
    push_cast
    field_simp
  · refine ⟨2,?_⟩
    push_cast
    field_simp
    linear_combination t

def pack (I : Targets) (a b c : ℕ) := I.biUnion (packet a b c)

theorem pack_size {I : Targets} {a b c : ℕ} (pa : 0 < a) (ab : a < b) (bc : b < c)
    (eq : b*b = a*c) (pos : ∀ x ∈ I, 0 < x) (dis : (I:Set ℕ).PairwiseDisjoint (packet a b c)) :
    (pack I a b c).card = 3*I.card ∧ F (pack I a b c) ≤ 2*I.card := by
  constructor
  · have card (x : ℕ) (hx : x ∈ I) : (packet a b c x).card = 3 := by
      have h := Nat.mul_lt_mul_of_pos_right ab (pos x hx)
      have g := Nat.mul_lt_mul_of_pos_right bc (pos x hx)
      simp [packet,h.ne,g.ne,(h.trans g).ne]
    rw [pack,card_biUnion dis,sum_congr rfl card,sum_const,smul_eq_mul,mul_comm]
  · exact (multi _ _).trans ((sum_le_sum fun x hx =>
      packet_line pa ab eq x (pos x hx)).trans (by simp [mul_comm]))

def I (k : ℕ) := window (18375*k) (26460*k)
def J (k : ℕ) := band (441*k) (900*k)
def K (k : ℕ) := band (252*k) (441*k)
def U (k : ℕ) := pack (I k) 9 15 25
def V (k : ℕ) := pack (J k) 25 35 49
def W (k : ℕ) := pack (K k) 49 63 81
def allOdd (k : ℕ) := window (165375*k) (661500*k)

theorem sizeU (k : ℕ) :
    (U k).card = 3*(I k).card ∧ F (U k) ≤ 2*(I k).card := by
  apply pack_size (by decide) (by decide) (by decide) (by decide)
  · intro x hx
    exact lt_of_le_of_lt (Nat.zero_le _) (in_window.mp hx).1
  intro x hx y hy ne
  obtain ⟨a1,a2,_⟩ := in_window.mp hx
  obtain ⟨b1,b2,_⟩ := in_window.mp hy
  simp only [Function.onFun,disjoint_left,packet,mem_insert,mem_singleton]
  intro z h g
  rcases h with rfl|rfl|rfl <;> rcases g with h|h|h <;> omega

theorem subU (k : ℕ) : U k ⊆ allOdd k := by
  intro x hx
  obtain ⟨u,hu,h⟩ := mem_biUnion.mp hx
  obtain ⟨i,j,o⟩ := in_window.mp hu
  rw [Nat.odd_iff] at o
  simp only [packet,mem_insert,mem_singleton] at h
  apply in_window.mpr
  rw [Nat.odd_iff]
  rcases h with rfl|rfl|rfl <;> omega

theorem sizeV (k : ℕ) :
    (V k).card = 3*(J k).card ∧ F (V k) ≤ 2*(J k).card := by
  apply pack_size (by decide) (by decide) (by decide) (by decide)
  · intro x hx
    exact lt_of_le_of_lt (Nat.zero_le _) (band_spec hx).1
  intro x hx y hy ne
  obtain ⟨a1,a2,_,x3,x5⟩ := band_spec hx
  obtain ⟨b1,b2,_,y3,y5⟩ := band_spec hy
  simp only [Function.onFun,disjoint_left,packet,mem_insert,mem_singleton]
  intro z h g
  rcases h with rfl|rfl|rfl <;> rcases g with h|h|h <;> omega

theorem subV (k : ℕ) : V k ⊆ allOdd k := by
  intro x hx
  obtain ⟨u,hu,h⟩ := mem_biUnion.mp hx
  obtain ⟨i,j,o,_⟩ := band_spec hu

  simp only [packet,mem_insert,mem_singleton] at h
  apply in_window.mpr
  rw [Nat.odd_iff]
  rcases h with rfl|rfl|rfl <;> omega

theorem sizeW (k : ℕ) :
    (W k).card = 3*(K k).card ∧ F (W k) ≤ 2*(K k).card := by
  apply pack_size (by decide) (by decide) (by decide) (by decide)
  · intro x hx
    exact lt_of_le_of_lt (Nat.zero_le _) (band_spec hx).1
  intro x hx y hy ne
  obtain ⟨a1,a2,_,x3,x5⟩ := band_spec hx
  obtain ⟨b1,b2,_,y3,y5⟩ := band_spec hy
  simp only [Function.onFun,disjoint_left,packet,mem_insert,mem_singleton]
  intro z h g
  rcases h with rfl|rfl|rfl <;> rcases g with h|h|h <;> omega

theorem subW (k : ℕ) : W k ⊆ allOdd k := by
  intro x hx
  obtain ⟨u,hu,h⟩ := mem_biUnion.mp hx
  obtain ⟨i,j,o,_⟩ := band_spec hu

  simp only [packet,mem_insert,mem_singleton] at h
  apply in_window.mpr
  rw [Nat.odd_iff]
  rcases h with rfl|rfl|rfl <;> omega

theorem disUV (k : ℕ) : Disjoint (U k) (V k) := by
  apply disjoint_left.mpr
  intro z hz gz
  obtain ⟨x,hx,h⟩ := mem_biUnion.mp hz
  obtain ⟨y,hy,g⟩ := mem_biUnion.mp gz
  obtain ⟨a1,a2,_⟩ := in_window.mp hx
  obtain ⟨b1,b2,_,y3,y5⟩ := band_spec hy
  simp only [packet,mem_insert,mem_singleton] at h g
  rcases h with rfl|rfl|rfl <;> rcases g with h|h|h <;> omega

theorem disUW (k : ℕ) : Disjoint (U k) (W k) := by
  apply disjoint_left.mpr
  intro z hz gz
  obtain ⟨x,hx,h⟩ := mem_biUnion.mp hz
  obtain ⟨y,hy,g⟩ := mem_biUnion.mp gz
  obtain ⟨a1,a2,_⟩ := in_window.mp hx
  obtain ⟨b1,b2,_,y3,y5⟩ := band_spec hy
  simp only [packet,mem_insert,mem_singleton] at h g
  rcases h with rfl|rfl|rfl <;> rcases g with h|h|h <;> omega

theorem disVW (k : ℕ) : Disjoint (V k) (W k) := by
  apply disjoint_left.mpr
  intro z hz gz
  obtain ⟨x,hx,h⟩ := mem_biUnion.mp hz
  obtain ⟨y,hy,g⟩ := mem_biUnion.mp gz
  obtain ⟨a1,a2,_,x3,x5⟩ := band_spec hx
  obtain ⟨b1,b2,_,y3,y5⟩ := band_spec hy
  simp only [packet,mem_insert,mem_singleton] at h g
  rcases h with rfl|rfl|rfl <;> rcases g with h|h|h <;> omega

end First.OddCover



