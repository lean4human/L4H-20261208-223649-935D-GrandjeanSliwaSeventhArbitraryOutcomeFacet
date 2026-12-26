import Target
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic

open scoped BigOperators
open SliwaSeventhFacet

theorem SliwaSeventhFacet.bracket_vertex {K : ℕ} (a : Strategy K) (m : Settings)
    (f : ℤ → ℤ → ℤ → ℤ) :
    bracket (vertex a) m f =
      ((f (a.1 m.1 : ℤ) (a.2.1 m.2.1 : ℤ) (a.2.2 m.2.2 : ℤ) % (K : ℤ) : ℤ) : ℝ) := by
  classical
  let o₀ : Outcomes K := (a.1 m.1,a.2.1 m.2.1,a.2.2 m.2.2)
  unfold bracket
  rw [Finset.sum_eq_single o₀]
  · simp [vertex,o₀]
  · intro o _ h
    have hh : ¬ (a.1 m.1 = o.1 ∧ a.2.1 m.2.1 = o.2.1 ∧ a.2.2 m.2.2 = o.2.2) := by
      intro he
      apply h
      exact Prod.ext he.1.symm (Prod.ext he.2.1.symm he.2.2.symm)
    simp [vertex,hh]
  · exact fun hn => False.elim (hn (Finset.mem_univ _))

def SliwaSeventhFacet.baseSum {K : ℕ} (a : Strategy K) : ℤ :=
  ((a.1 0 : ℤ)+(a.2.1 0 : ℤ)+(a.2.2 0 : ℤ)) % (K : ℤ)

def SliwaSeventhFacet.otherSum {K : ℕ} (a : Strategy K) : ℤ :=
  ((a.1 1 : ℤ)+(a.2.1 1 : ℤ)+(a.2.2 1 : ℤ)) % (K : ℤ)

def SliwaSeventhFacet.partySums {K : ℕ} (a : Strategy K) : ℤ × ℤ × ℤ :=
  (((a.1 0 : ℤ)+(a.1 1 : ℤ)) % (K : ℤ),
   ((a.2.1 0 : ℤ)+(a.2.1 1 : ℤ)) % (K : ℤ),
   ((a.2.2 0 : ℤ)+(a.2.2 1 : ℤ)) % (K : ℤ))

def SliwaSeventhFacet.tripleTotal (d : ℤ × ℤ × ℤ) : ℤ := d.1+d.2.1+d.2.2

def SliwaSeventhFacet.comparisons (s : ℤ) (d : ℤ × ℤ × ℤ) : ℤ :=
  (if s<d.1 then 1 else 0)+(if s<d.2.1 then 1 else 0)+(if s<d.2.2 then 1 else 0)

def SliwaSeventhFacet.winding {K : ℕ} (a : Strategy K) : ℤ :=
  (tripleTotal (partySums a)-baseSum a-otherSum a)/(K : ℤ)

theorem SliwaSeventhFacet.partySums_congr {K : ℕ} (a : Strategy K) :
    tripleTotal (partySums a) ≡ baseSum a+otherSum a [ZMOD (K : ℤ)] := by
  let m := (K : ℤ)
  have h₀ := (Int.mod_modEq ((a.1 0 : ℤ)+(a.1 1 : ℤ)) m).add
    ((Int.mod_modEq ((a.2.1 0 : ℤ)+(a.2.1 1 : ℤ)) m).add
      (Int.mod_modEq ((a.2.2 0 : ℤ)+(a.2.2 1 : ℤ)) m))
  have h₁ := (Int.mod_modEq ((a.1 0 : ℤ)+(a.2.1 0 : ℤ)+(a.2.2 0 : ℤ)) m).add
    (Int.mod_modEq ((a.1 1 : ℤ)+(a.2.1 1 : ℤ)+(a.2.2 1 : ℤ)) m)
  rw [show ((a.1 0 : ℤ)+(a.1 1 : ℤ))+(((a.2.1 0 : ℤ)+(a.2.1 1 : ℤ))+((a.2.2 0 : ℤ)+(a.2.2 1 : ℤ))) =
    ((a.1 0 : ℤ)+(a.2.1 0 : ℤ)+(a.2.2 0 : ℤ))+((a.1 1 : ℤ)+(a.2.1 1 : ℤ)+(a.2.2 1 : ℤ)) by ring] at h₀
  simpa only [tripleTotal,partySums,baseSum,otherSum,add_assoc] using h₀.trans h₁.symm

theorem SliwaSeventhFacet.partySums_total {K : ℕ} (a : Strategy K) :
    tripleTotal (partySums a) = baseSum a+otherSum a+(K : ℤ)*winding a := by
  have h := Int.modEq_iff_dvd.mp (partySums_congr a).symm
  have he : tripleTotal (partySums a)-(baseSum a+otherSum a) =
      tripleTotal (partySums a)-baseSum a-otherSum a := by ring
  rw [he] at h
  unfold winding
  linarith only [Int.mul_ediv_cancel' h]

theorem SliwaSeventhFacet.residue_range {K : ℕ} (hK : 0 < K) (a : Strategy K) :
    (0 ≤ baseSum a ∧ baseSum a < K) ∧ (0 ≤ otherSum a ∧ otherSum a < K) ∧
    (0 ≤ (partySums a).1 ∧ (partySums a).1 < K) ∧
    (0 ≤ (partySums a).2.1 ∧ (partySums a).2.1 < K) ∧
    (0 ≤ (partySums a).2.2 ∧ (partySums a).2.2 < K) := by
  have hm : 0 < (K : ℤ) := by exact_mod_cast hK
  exact ⟨⟨Int.emod_nonneg _ hm.ne',Int.emod_lt_of_pos _ hm⟩,
    ⟨Int.emod_nonneg _ hm.ne',Int.emod_lt_of_pos _ hm⟩,
    ⟨Int.emod_nonneg _ hm.ne',Int.emod_lt_of_pos _ hm⟩,
    ⟨Int.emod_nonneg _ hm.ne',Int.emod_lt_of_pos _ hm⟩,
    ⟨Int.emod_nonneg _ hm.ne',Int.emod_lt_of_pos _ hm⟩⟩

theorem SliwaSeventhFacet.residue_sub (m a b : ℤ)
    (ha : 0 ≤ a ∧ a < m) (hb : 0 ≤ b ∧ b < m) :
    (a-b)%m = a-b+m*(if a<b then 1 else 0) := by
  split
  next h =>
    have hh : (a-b+m)%m = (a-b)%m := by simp
    rw [← hh,Int.emod_eq_of_lt (by omega : 0 ≤ a-b+m) (by omega : a-b+m < m),mul_one]
  next h =>
    rw [Int.emod_eq_of_lt (by omega : 0 ≤ a-b) (by omega : a-b < m),mul_zero,add_zero]

theorem SliwaSeventhFacet.residue_neg_sub_one (m a : ℤ) (ha : 0 ≤ a ∧ a < m) :
    (-a-1)%m = m-1-a := by
  have hh : (m-1-a+m*(-1))%m = (m-1-a)%m := Int.add_mul_emod_self_left _ _ _
  rw [Int.emod_eq_of_lt (by omega : 0 ≤ m-1-a) (by omega : m-1-a < m)] at hh
  convert hh using 2
  ring

theorem SliwaSeventhFacet.residue_neg (m a : ℤ) (hm : 0 < m) (ha : 0 ≤ a ∧ a < m) :
    (-a)%m = -a+m*(1-(if a=0 then 1 else 0)) := by
  rw [← zero_sub a, residue_sub m 0 a ⟨le_rfl,hm⟩ ha]
  by_cases h : a=0 <;> simp [h,show 0 < a ↔ a ≠ 0 by omega]

theorem SliwaSeventhFacet.residue_sub_one (m a : ℤ) (hm : 1 < m) (ha : 0 ≤ a ∧ a < m) :
    (a-1)%m = a-1+m*(if a=0 then 1 else 0) := by
  rw [residue_sub m a 1 ⟨ha.1,ha.2⟩ ⟨by omega,hm⟩]
  by_cases h : a = 0
  · simp [h]
  · have hh : ¬a < 1 := by omega
    simp [h,hh]
