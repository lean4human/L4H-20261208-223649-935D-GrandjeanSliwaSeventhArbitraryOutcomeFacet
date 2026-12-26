import IndicatorRank
import Mathlib.Data.ZMod.Basic

open scoped BigOperators
open SliwaSeventhFacet

noncomputable def SliwaSeventhFacet.restrictSaturators (K : ℕ) :
    (Strategy K → ℝ) →ₗ[ℝ] (Saturator K → ℝ) where
  toFun f a := f a.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem SliwaSeventhFacet.saturatorEval_comp {K : ℕ} :
    deterministicEval (Subtype.val : Saturator K → Strategy K) =
      (restrictSaturators K).comp (deterministicEval (id : Strategy K → Strategy K)) := by
  ext f a
  rfl

theorem SliwaSeventhFacet.saturatorEval_range {K : ℕ} :
    LinearMap.range (deterministicEval (Subtype.val : Saturator K → Strategy K)) =
      Submodule.span ℝ (Set.range (fun i : ProductIndex K => fun a : Saturator K =>
        productColumn i a.val)) := by
  rw [saturatorEval_comp,LinearMap.range_comp,evalRange_indicator,Submodule.map_span]
  congr 1
  ext f
  constructor
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨i,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨productColumn i,⟨i,rfl⟩,rfl⟩

noncomputable def SliwaSeventhFacet.saturationRestriction (K : ℕ) :
    LinearMap.range (deterministicEval (id : Strategy K → Strategy K)) →ₗ[ℝ] (Saturator K → ℝ) :=
  (restrictSaturators K).comp (LinearMap.range (deterministicEval (id : Strategy K → Strategy K))).subtype

theorem SliwaSeventhFacet.saturationRestriction_range (K : ℕ) :
    LinearMap.range (saturationRestriction K) =
      LinearMap.range (deterministicEval (Subtype.val : Saturator K → Strategy K)) := by
  rw [saturationRestriction,saturatorEval_comp,LinearMap.range_comp,LinearMap.range_comp,
    Submodule.range_subtype]

theorem SliwaSeventhFacet.facet_iff_restriction_kernel {K : ℕ} (hK : 2 ≤ K) :
    (Module.finrank ℝ (vectorSpan ℝ (equalityFace K))+1 =
      Module.finrank ℝ (vectorSpan ℝ (localPolytope K))) ↔
    Module.finrank ℝ (LinearMap.ker (saturationRestriction K)) = 1 := by
  rw [facet_iff_evaluation hK]
  have hr := (saturationRestriction K).finrank_range_add_finrank_ker
  rw [saturationRestriction_range] at hr
  change _ + _ = Module.finrank ℝ (LinearMap.range (deterministicEval (id : Strategy K → Strategy K))) at hr
  constructor <;> intro h
  · exact Nat.add_left_cancel (hr.trans h.symm)
  · exact (congrArg (fun x => Module.finrank ℝ (LinearMap.range (deterministicEval (Subtype.val : Saturator K → Strategy K))) + x) h).symm.trans hr

/-- Each small-case determinant is a minor of the indicator expression on actual saturating rows. -/
theorem SliwaSeventhFacet.minor_rank_lower {K n : ℕ} {p : ℕ}
    (rows : Fin n → Saturator K) (cols : Fin n → ProductIndex K)
    (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : ∀ i j, (A i j : ℝ) = productColumn (cols j) (rows i).val)
    (hdet : (A.map (Int.castRingHom (ZMod p))).det ≠ 0) :
    n ≤ Module.finrank ℝ (LinearMap.range (deterministicEval (Subtype.val : Saturator K → Strategy K))) := by
  classical
  have h₁ : A.det ≠ 0 := by
    intro h
    apply hdet
    change ((Int.castRingHom (ZMod p)).mapMatrix A).det = 0
    rw [← RingHom.map_det, h, map_zero]
  have h₂ : (A.map (Int.castRingHom ℝ)).det ≠ 0 := by
    change ((Int.castRingHom ℝ).mapMatrix A).det ≠ 0
    rw [← RingHom.map_det]
    change (A.det : ℝ) ≠ 0
    exact_mod_cast h₁
  let B : Matrix (Saturator K) (ProductIndex K) ℝ := fun r c => productColumn c r.val
  have hB : A.map (Int.castRingHom ℝ) = B.submatrix rows cols := by
    ext i j
    exact hA i j
  have hh := Matrix.rank_submatrix_le B rows cols
  rw [← hB,Matrix.rank_of_det_ne_zero h₂,Fintype.card_fin] at hh
  rw [saturatorEval_range]
  exact hh.trans_eq (Matrix.rank_eq_finrank_span_cols B)
