import ResidueCount

namespace First.Spectrum
open Finset
noncomputable section
open scoped Classical

def bucket (M a b t n : ℕ) := (localSet M n).filter (fun s => t*s ≡ a [MOD b])
def bill (M a b t n : ℕ) := F (bucket M a b t n)
def table (M a b n : ℕ) := ∑ t ∈ rough M n, bill M a b t (n/t)
def piece (M b s n : ℕ) := F ((localSet M n).filter (fun i => i ≡ s [MOD b]))
def delta (M b i : ℕ) := piece M b (i+1) (i+1) - piece M b (i+1) i

theorem bill_incr (M a b t : ℕ) : Monotone (bill M a b t) :=
  fun _ _ h => mono (filter_subset_filter _ (filter_subset_filter _ (Icc_subset_Icc_right h)))

theorem table_mono (M a b : ℕ) : Monotone (table M a b) := by
  intro m n h
  have s : rough M m ⊆ rough M n := filter_subset_filter _ (Icc_subset_Icc_right h)
  exact (sum_le_sum (s:=rough M m) (fun t _ => bill_incr M a b t (Nat.div_le_div_right h))).trans
    (sum_le_sum_of_subset s)

theorem delta_support {M i : ℕ} (h : ¬ i+1 ∣ M) (b : ℕ) : delta M b i = 0 := by
  have e : localSet M (i+1) = localSet M i := by
    ext x
    simp only [localSet,mem_filter,mem_Icc]
    by_cases g : x = i+1
    · simp [g,h]
    omega
  simp [delta,piece,e]

theorem bill_jump {a b : ℕ} (c : a.Coprime b) (M t i : ℕ) :
    bill M a b t (i+1) - bill M a b t i =
      if t*(i+1) ≡ a [MOD b] then delta M b i else 0 := by
  split
  next h =>
    have g : (t*(i+1)).Coprime b := h.gcd_eq.trans c.gcd_eq_one
    have p := g.of_dvd_left (dvd_mul_right t (i+1))
    have w (n : ℕ) : bill M a b t n = piece M b (i+1) n := by
      unfold bill bucket piece
      congr 1
      apply filter_congr
      intro x _
      exact ⟨fun e => Nat.ModEq.cancel_left_of_coprime p.symm.gcd_eq_one (e.trans h.symm),
        fun e => (e.mul_left t).trans h⟩
    rw [w,w,delta]
  next h =>
    have e : bucket M a b t (i+1) = bucket M a b t i := by
      ext x
      simp only [bucket,localSet,mem_filter,mem_Icc]
      by_cases g : x = i+1
      · simp [g,h]
      rw [show x ≤ i+1 ↔ x ≤ i by omega]
    simp [bill,e]

theorem bill_sum {a b M : ℕ} (c : a.Coprime b) (hm : 0 < M) (t r : ℕ) :
    bill M a b t r = ∑ i ∈ range M, if i+1 ≤ r ∧ t*(i+1) ≡ a [MOD b] then delta M b i else 0 := by
  have g : localSet M (min M r) = localSet M r := by
    ext x
    simp only [localSet,mem_filter,mem_Icc]
    exact ⟨fun ⟨⟨u,v⟩,d⟩ => ⟨⟨u,v.trans (min_le_right _ _)⟩,d⟩,
      fun ⟨⟨u,v⟩,d⟩ => ⟨⟨u,le_min (Nat.le_of_dvd hm d) v⟩,d⟩⟩
  have z : bill M a b t 0 = 0 := by simp [bill,bucket,localSet]
  have e : (range M).filter (fun i => i+1 ≤ r) = range (min M r) := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  have h := sum_range_tsub (bill_incr M a b t) (min M r)
  rw [z,Nat.sub_zero,← e] at h
  simp_rw [bill_jump c] at h
  rw [sum_filter] at h
  simp only [ite_and]
  exact (h.trans (by rw [bill,bill,bucket,bucket,g])).symm

theorem table_sum {a b M : ℕ} (c : a.Coprime b) (hm : 0 < M) (n : ℕ) :
    table M a b n = ∑ i ∈ range M, (row M a b (i+1) (n/(i+1))).card * delta M b i := by
  unfold table
  simp_rw [bill_sum c hm]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← sum_filter,sum_const,smul_eq_mul]
  congr 2
  ext t
  simp only [row,rough,mem_filter,mem_Icc]
  constructor
  · rintro ⟨⟨⟨ht,_⟩,ct⟩,u,w⟩
    exact ⟨⟨⟨ht,(Nat.le_div_iff_mul_le (by omega)).mpr
      (by rw [mul_comm]; exact (Nat.le_div_iff_mul_le ht).mp u)⟩,ct⟩,w⟩
  · rintro ⟨⟨⟨ht,u⟩,ct⟩,w⟩
    exact ⟨⟨⟨ht,u.trans (Nat.div_le_self _ _)⟩,ct⟩,
      (Nat.le_div_iff_mul_le ht).mpr (by rw [mul_comm]; exact
        (Nat.le_div_iff_mul_le (by omega : 0 < i+1)).mp u),w⟩

def numerator (M b : ℕ) := ∑ i ∈ range M, (M/(i+1)*(rough M M).card)*delta M b i

theorem table_dilate {M a b : ℕ} (hm : 0 < M) (hb : 0 < b) (c : a.Coprime b) (cm : M.Coprime b)
    (k : ℕ) : table M a b (b*(k*(M*M))) = k * numerator M b := by
  rw [table_sum c hm,numerator,mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases d : i+1 ∣ M
  · have e : b*(k*(M*M))/(i+1) = (k*(M/(i+1)))*(M*b) := by
      rw [show b*(k*(M*M)) = (k*(M*b))*M by ring,Nat.mul_div_assoc _ d]
      ring
    rw [e,row_period hm hb cm d]
    ring
  simp [delta_support d]

end
end First.Spectrum
