import Minimizers
namespace First.Spectrum
open Finset

def rep (M x : ℕ) := if x%M = 0 then M else x%M

theorem rep_mem {M : ℕ} (hm : 0 < M) (x : ℕ) : rep M x ∈ Icc 1 M := by
  rw [rep,mem_Icc]
  split <;> have := Nat.mod_lt x hm <;> omega

theorem rep_eq (M x : ℕ) : rep M x ≡ x [MOD M] := by
  rw [rep]
  split
  next h =>
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_refl M)).trans
      (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_of_mod_eq_zero h)).symm
  exact Nat.mod_modEq _ _

theorem rep_unique {M x y : ℕ} (hx : x ∈ Icc 1 M) (hy : y ∈ Icc 1 M)
    (e : x ≡ y [MOD M]) : x = y := by
  obtain ⟨a,b⟩ := mem_Icc.mp hx
  obtain ⟨c,d⟩ := mem_Icc.mp hy
  have := (Nat.ModEq.sub_right a c e).eq_of_lt_of_lt (by omega) (by omega)
  omega

def row (M a b s n : ℕ) := (rough M n).filter (fun t => t*s ≡ a [MOD b])

theorem row_base {M b s : ℕ} (hm : 0 < M) (hb : 0 < b) (cm : M.Coprime b)
    (ds : s ∣ M) (a : ℕ) : (row M a b s (M*b)).card = (rough M M).card := by
  have ps := Nat.pos_of_dvd_of_pos ds hm
  have cs := cm.of_dvd_left ds
  obtain ⟨j,h⟩ := choose_digit ps hb cs a
  have v : j 1*s ≡ a [MOD b] := by simpa using (h 1).2
  refine card_bij (fun x _ => rep M x) ?_ ?_ ?_
  · intro x hx
    obtain ⟨m,_⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨rep_mem hm _,(rep_eq M x).gcd_eq.trans (mem_filter.mp m).2.gcd_eq_one⟩
  · intro x hx y hy e
    obtain ⟨rx,ex⟩ := mem_filter.mp hx
    obtain ⟨ry,ey⟩ := mem_filter.mp hy
    have g := Nat.ModEq.cancel_right_of_coprime cs.symm.gcd_eq_one (ex.trans ey.symm)
    have l : x ≡ y [MOD M] := (rep_eq M x).symm.trans (by rw [e]; exact rep_eq _ _)
    exact rep_unique (mem_filter.mp rx).1 (mem_filter.mp ry).1
      ((Nat.modEq_and_modEq_iff_modEq_mul cm).mp ⟨l,g⟩)
  intro y hy
  obtain ⟨r,co⟩ := mem_filter.mp hy
  let z := Nat.chineseRemainder cm y (j 1)
  let x := rep (M*b) z.val
  have mm : x ≡ y [MOD M] :=
    ((rep_eq _ _).of_dvd (dvd_mul_right M b)).trans z.property.1
  have bb : x ≡ j 1 [MOD b] :=
    ((rep_eq _ _).of_dvd (dvd_mul_left b M)).trans z.property.2
  have q : x ∈ row M a b s (M*b) := mem_filter.mpr
    ⟨mem_filter.mpr ⟨rep_mem (Nat.mul_pos hm hb) _,mm.gcd_eq.trans co.gcd_eq_one⟩,
      (bb.mul_right s).trans v⟩
  exact ⟨x,q,rep_unique (rep_mem hm x) r ((rep_eq M x).trans mm)⟩

theorem row_sum (M a b s n : ℕ) :
    (row M a b s n).card = ∑ i ∈ range n, if (i+1).Coprime M ∧ (i+1)*s ≡ a [MOD b] then 1 else 0 := by
  rw [sum_boole,Nat.cast_id]
  refine card_bij' (fun i _ => i-1) (fun i _ => i+1) ?_ ?_ ?_ ?_
  · intro i hi
    obtain ⟨r,e⟩ := mem_filter.mp hi
    obtain ⟨h,c⟩ := mem_filter.mp r
    obtain ⟨l,u⟩ := mem_Icc.mp h
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),by rw [Nat.sub_add_cancel l]; exact ⟨c,e⟩⟩
  · intro i hi
    obtain ⟨h,c,e⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,mem_range.mp h⟩,c⟩,e⟩
  · exact fun i hi => Nat.sub_add_cancel (mem_Icc.mp (mem_filter.mp (mem_filter.mp hi).1).1).1
  · exact fun i _ => Nat.add_sub_cancel i 1

theorem row_period {M b s : ℕ} (hm : 0 < M) (hb : 0 < b) (cm : M.Coprime b)
    (ds : s ∣ M) (a k : ℕ) : (row M a b s (k*(M*b))).card = k*(rough M M).card := by
  induction k with
  | zero => simp [row_sum]
  | succ k ih =>
    rw [Nat.succ_mul,Nat.succ_mul,← ih,← row_base hm hb cm ds a,
      row_sum,row_sum M a b s (k*(M*b)),row_sum M a b s (M*b),sum_range_add]
    congr 1
    apply sum_congr rfl
    intro i _
    have e : k*(M*b)+i+1 ≡ i+1 [MOD M*b] := by
      rw [show k*(M*b)+i+1 = i+1+k*(M*b) by omega]
      simp
    have g := (e.of_dvd (dvd_mul_left b M)).mul_right s
    have c : (k*(M*b)+i+1).Coprime M ↔ (i+1).Coprime M := by
      rw [Nat.coprime_iff_gcd_eq_one,(e.of_dvd (dvd_mul_right M b)).gcd_eq,Nat.coprime_iff_gcd_eq_one]
    exact if_congr (and_congr c ⟨fun h => g.symm.trans h,fun h => g.trans h⟩) rfl rfl

end First.Spectrum
