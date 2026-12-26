import FacetReduction

open scoped BigOperators
open SliwaSeventhFacet

def SliwaSeventhFacet.strictStrategy (K : ℕ) (hK : 2 ≤ K) : Strategy K :=
  (fun x => if x = 0 then ⟨1,by omega⟩ else ⟨0,by omega⟩,
   fun _ => ⟨0,by omega⟩,fun _ => ⟨0,by omega⟩)

theorem SliwaSeventhFacet.strictStrategy_slack {K : ℕ} (hK : 2 ≤ K) :
    6*((K : ℝ)-1) < bellValue (vertex (strictStrategy K hK)) := by
  have hb := vertex_bound_and_eq hK (strictStrategy K hK)
  apply lt_of_le_of_ne hb.1
  intro h
  have hf := hb.2.mp h.symm
  have hs : baseSum (strictStrategy K hK) = 1 := by
    have hlt : (1 : ℤ) < (K : ℤ) := by omega
    simpa [strictStrategy,baseSum] using Int.emod_eq_of_lt (by norm_num : 0 ≤ (1:ℤ)) hlt
  have ht : otherSum (strictStrategy K hK) = 0 := by simp [strictStrategy,otherSum]
  simp [saturationStratum,hs,ht] at hf

private noncomputable def slackLin (K : ℕ) : Behavior K →ₗ[ℝ] ℝ :=
  bellLin K - (6*((K : ℝ)-1)) • settingMass (0,0,0)

private theorem eval_from_form {K : ℕ} (L : Behavior K →ₗ[ℝ] ℝ) :
    (fun a : Strategy K => L (vertex a)) ∈
      LinearMap.range (deterministicEval (id : Strategy K → Strategy K)) := by
  classical
  let δ (c : Coordinate K) : Behavior K :=
    fun m o => if c = (m,o) then 1 else 0
  refine ⟨fun c => L (δ c),?_⟩
  funext a
  have he (v : Behavior K) : (∑ c : Coordinate K, (v c.1 c.2) • δ c) = v := by
    funext m o
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,δ,mul_ite,mul_one,mul_zero,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  change (∑ c : Coordinate K, vertex a c.1 c.2 * L (δ c)) = L (vertex a)
  calc
    _ = L (∑ c : Coordinate K, vertex a c.1 c.2 • δ c) := by
      simp only [map_sum,map_smul,smul_eq_mul]
    _ = _ := congrArg L (he (vertex a))

theorem SliwaSeventhFacet.restriction_kernel_positive {K : ℕ} (hK : 2 ≤ K) :
    1 ≤ Module.finrank ℝ (LinearMap.ker (saturationRestriction K)) := by
  classical
  let L := slackLin K
  let f : LinearMap.range (deterministicEval (id : Strategy K → Strategy K)) :=
    ⟨fun a => L (vertex a),eval_from_form L⟩
  have hker : f ∈ LinearMap.ker (saturationRestriction K) := by
    rw [LinearMap.mem_ker]
    funext a
    change L (vertex a.val) = 0
    have h := (vertex_bound_and_eq hK a.val).2.mpr a.property
    change bellValue (vertex a.val) - (6*((K : ℝ)-1))*settingMass (0,0,0) (vertex a.val) = 0
    rw [h,vertex_mass,mul_one,sub_self]
  have hf : f ≠ 0 := by
    intro h
    have he : L (vertex (strictStrategy K hK)) = 0 :=
      congrArg (fun x : LinearMap.range (deterministicEval (id : Strategy K → Strategy K)) =>
        x.val (strictStrategy K hK)) h
    change bellValue (vertex (strictStrategy K hK)) -
      (6*((K : ℝ)-1))*settingMass (0,0,0) (vertex (strictStrategy K hK)) = 0 at he
    rw [vertex_mass,mul_one] at he
    linarith only [strictStrategy_slack hK,he]
  rw [Submodule.one_le_finrank_iff]
  intro he
  rw [he,Submodule.mem_bot] at hker
  exact hf hker

theorem SliwaSeventhFacet.facet_from_large_minor {K : ℕ} (hK : 2 ≤ K) {p : ℕ}
    (rows : Fin ((2*K-1)^3-1) → Saturator K) (cols : Fin ((2*K-1)^3-1) → ProductIndex K)
    (A : Matrix (Fin ((2*K-1)^3-1)) (Fin ((2*K-1)^3-1)) ℤ)
    (hA : ∀ i j, (A i j : ℝ) = productColumn (cols j) (rows i).val)
    (hdet : (A.map (Int.castRingHom (ZMod p))).det ≠ 0) :
    Module.finrank ℝ (vectorSpan ℝ (equalityFace K))+1 =
      Module.finrank ℝ (vectorSpan ℝ (localPolytope K)) := by
  rw [facet_iff_restriction_kernel hK]
  have hp := restriction_kernel_positive hK
  classical
  have hd := minor_rank_lower rows cols A hA hdet
  have hr := (saturationRestriction K).finrank_range_add_finrank_ker
  rw [saturationRestriction_range] at hr
  change _ + _ = Module.finrank ℝ (LinearMap.range (deterministicEval (id : Strategy K → Strategy K))) at hr
  rw [local_evaluation_dimension (by omega : 0 < K)] at hr
  have hR : Module.finrank ℝ (LinearMap.range (deterministicEval (Subtype.val : Saturator K → Strategy K))) +
      Module.finrank ℝ (LinearMap.ker (saturationRestriction K)) = (2*K-1)^3 := hr
  omega
