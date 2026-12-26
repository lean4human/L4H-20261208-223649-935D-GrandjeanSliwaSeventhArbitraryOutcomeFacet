import EqualityArithmetic
import Mathlib.Analysis.Convex.Combination

open scoped BigOperators
open SliwaSeventhFacet

theorem SliwaSeventhFacet.vertex_bound_and_eq {K : ℕ} (hK : 2 ≤ K) (a : Strategy K) :
    6*((K : ℝ)-1) ≤ bellValue (vertex a) ∧
      (bellValue (vertex a) = 6*((K : ℝ)-1) ↔
        saturationStratum (K : ℤ) (baseSum a) (otherSum a) (partySums a)) := by
  have hM : 0 < (K : ℤ) := by omega
  rcases residue_range (by omega : 0 < K) a with ⟨hs,ht,h₁,h₂,h₃⟩
  have hh := integralSlack_nonneg_and_eq _ _ _ _ _ hM hs ht h₁ h₂ h₃ (partySums_total a)
  have h := bellValue_vertex_slack hK a
  constructor
  · have hp := mul_nonneg hM.le hh.1
    have hc : 0 ≤ (↑((K : ℤ)*integralSlack (baseSum a) (otherSum a) (winding a) (partySums a)) : ℝ) := by
      exact_mod_cast hp
    linarith only [h,hc]
  · rw [← hh.2]
    constructor
    · intro he
      rw [he,sub_self] at h
      have hi : (K : ℤ)*integralSlack (baseSum a) (otherSum a) (winding a) (partySums a) = 0 := by
        exact_mod_cast h.symm
      exact (mul_eq_zero.mp hi).resolve_left hM.ne'
    · intro he
      rw [he,mul_zero,Int.cast_zero] at h
      linarith only [h]

abbrev SliwaSeventhFacet.Saturator (K : ℕ) :=
  {a : Strategy K // saturationStratum (K : ℤ) (baseSum a) (otherSum a) (partySums a)}

noncomputable def SliwaSeventhFacet.bellLin (K : ℕ) : Behavior K →ₗ[ℝ] ℝ where
  toFun := bellValue
  map_add' p q := by
    unfold bellValue bracket
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
    ring
  map_smul' c p := by
    have hb (m : Settings) (f : ℤ → ℤ → ℤ → ℤ) :
        bracket (c • p) m f = c * bracket p m f := by
      unfold bracket
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro o _
      simp only [Pi.smul_apply,smul_eq_mul]
      ring
    unfold bellValue
    simp only [hb,RingHom.id_apply,smul_eq_mul]
    ring

private theorem weighted_sum_zero_filter {ι : Type*} (S : Finset ι) (w : ι → ℝ)
    (v : ι → ℝ) (b : ℝ) (hw : ∀ i ∈ S, 0 ≤ w i) (ht : S.sum w = 1)
    (hv : ∀ i ∈ S, b ≤ v i) (he : ∑ i ∈ S, w i * v i = b) :
    ∀ i ∈ S, w i ≠ 0 → v i = b := by
  have he' : ∑ i ∈ S, w i*(v i-b) = 0 := by
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,ht,he,one_mul,sub_self]
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i hi => mul_nonneg (hw i hi) (sub_nonneg.mpr (hv i hi)))).mp he'
  intro i hi hwi
  exact sub_eq_zero.mp ((mul_eq_zero.mp (hz i hi)).resolve_left hwi)

theorem SliwaSeventhFacet.equalityFace_as_hull {K : ℕ} (hK : 2 ≤ K) :
    equalityFace K = convexHull ℝ (Set.range fun a : Saturator K => vertex a.val) := by
  classical
  have hBell (a : Strategy K) : bellLin K (vertex a) = bellValue (vertex a) := rfl
  apply Set.Subset.antisymm
  · intro p hp
    have hmem : p ∈ convexHull ℝ (Set.range (vertex (K := K))) := hp.1
    rw [convexHull_range_eq_exists_affineCombination] at hmem
    obtain ⟨S,w,hw,hwt,hcomb⟩ := hmem
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hwt] at hcomb
    have hvalue : ∑ i ∈ S, w i * bellValue (vertex i) = 6*((K : ℝ)-1) := by
      rw [← hp.2,← show bellLin K p = bellValue p from rfl,← hcomb,map_sum]
      simp only [map_smul,hBell,smul_eq_mul]
    have hf := weighted_sum_zero_filter S w _ _ hw hwt
      (fun a _ => (vertex_bound_and_eq hK a).1) hvalue
    let T := S.filter (fun i => w i ≠ 0)
    have hwT : ∑ i ∈ T, w i = 1 := by
      rw [← hwt,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : w i = 0 <;> simp [hi]
    have hpT : ∑ i ∈ T, w i • vertex i = p := by
      rw [← hcomb,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : w i = 0 <;> simp [hi]
    rw [← hpT,← Finset.centerMass_eq_of_sum_1 _ _ hwT]
    apply Finset.centerMass_mem_convexHull
    · exact fun i hi => hw i (Finset.filter_subset _ _ hi)
    · rw [hwT]; norm_num
    · intro i hi
      have hm := Finset.mem_filter.mp hi
      exact ⟨⟨i,(vertex_bound_and_eq hK i).2.mp (hf i hm.1 hm.2)⟩,rfl⟩
  · intro p hp
    rw [convexHull_range_eq_exists_affineCombination] at hp
    obtain ⟨S,w,hw,hwt,hcomb⟩ := hp
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hwt] at hcomb
    constructor
    · change p ∈ convexHull ℝ (Set.range (vertex (K := K)))
      have hs : Set.range (fun a : Saturator K => vertex a.val) ⊆ Set.range (vertex (K := K)) :=
        fun _ ⟨a,ha⟩ => ⟨a.val,ha⟩
      apply convexHull_mono hs
      rw [convexHull_range_eq_exists_affineCombination]
      exact ⟨S,w,hw,hwt,by rw [Finset.affineCombination_eq_linear_combination _ _ _ hwt,hcomb]⟩
    · change bellLin K p = 6*((K : ℝ)-1)
      rw [← hcomb,map_sum]
      simp_rw [map_smul,hBell,(fun a : Saturator K => (vertex_bound_and_eq hK a.val).2.mpr a.property),
        smul_eq_mul,← Finset.sum_mul,hwt,one_mul]

def SliwaSeventhFacet.zeroStrategy (K : ℕ) (hK : 0 < K) : Strategy K :=
  (fun _ => ⟨0,hK⟩,fun _ => ⟨0,hK⟩,fun _ => ⟨0,hK⟩)

theorem SliwaSeventhFacet.zeroStrategy_saturates (K : ℕ) (hK : 0 < K) :
    saturationStratum (K : ℤ) (baseSum (zeroStrategy K hK))
      (otherSum (zeroStrategy K hK)) (partySums (zeroStrategy K hK)) := by
  right
  right
  simp [zeroStrategy,baseSum,otherSum,partySums]
