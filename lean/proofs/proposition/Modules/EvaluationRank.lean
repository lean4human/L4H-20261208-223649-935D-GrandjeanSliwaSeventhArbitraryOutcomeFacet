import VertexFace
import Mathlib.LinearAlgebra.Matrix.Rank

open scoped BigOperators
open SliwaSeventhFacet

noncomputable def SliwaSeventhFacet.settingMass {K : ℕ} (m : Settings) : Behavior K →ₗ[ℝ] ℝ where
  toFun p := ∑ o, p m o
  map_add' p q := by simp [Finset.sum_add_distrib]
  map_smul' c p := by simp [Finset.mul_sum,smul_eq_mul]

theorem SliwaSeventhFacet.vertex_mass {K : ℕ} (a : Strategy K) (m : Settings) :
    settingMass m (vertex a) = 1 := by
  classical
  let o₀ : Outcomes K := (a.1 m.1,a.2.1 m.2.1,a.2.2 m.2.2)
  change (∑ o, vertex a m o) = 1
  rw [Finset.sum_eq_single o₀]
  · simp [vertex,o₀]
  · intro o _ ho
    have he : ¬ (a.1 m.1 = o.1 ∧ a.2.1 m.2.1 = o.2.1 ∧ a.2.2 m.2.2 = o.2.2) := by
      intro h
      exact ho (Prod.ext h.1.symm (Prod.ext h.2.1.symm h.2.2.symm))
    simp [vertex,he]
  · exact fun h => False.elim (h (Finset.mem_univ _))

private theorem finrank_span_normalized {V : Type*} [AddCommGroup V] [Module ℝ V]
    [Module.Finite ℝ V] (L : V →ₗ[ℝ] ℝ) (s : Set V) (v₀ : V) (h₀ : v₀ ∈ s)
    (hL : ∀ v ∈ s, L v = 1) :
    Module.finrank ℝ (vectorSpan ℝ s)+1 = Module.finrank ℝ (Submodule.span ℝ s) := by
  let U := vectorSpan ℝ s
  let W := Submodule.span ℝ ({v₀} : Set V)
  have hU : U = Submodule.span ℝ ((fun v => v-v₀) '' s) :=
    vectorSpan_eq_span_vsub_set_right ℝ h₀
  have hker : U ≤ LinearMap.ker L := by
    rw [hU,Submodule.span_le]
    rintro _ ⟨v,hv,rfl⟩
    simp [hL v hv,hL v₀ h₀]
  have hv₀ : v₀ ≠ 0 := by
    intro h
    have he := hL v₀ h₀
    rw [h,map_zero] at he
    norm_num at he
  have hspan : U ⊔ W = Submodule.span ℝ s := by
    apply le_antisymm
    · apply sup_le
      · rw [hU,Submodule.span_le]
        rintro _ ⟨v,hv,rfl⟩
        exact (Submodule.span ℝ s).sub_mem (Submodule.subset_span hv) (Submodule.subset_span h₀)
      · exact Submodule.span_mono (Set.singleton_subset_iff.mpr h₀)
    · rw [Submodule.span_le]
      intro v hv
      have h₁ : v-v₀ ∈ U := by rw [hU]; exact Submodule.subset_span ⟨v,hv,rfl⟩
      have h₂ : v₀ ∈ W := Submodule.subset_span (Set.mem_singleton v₀)
      have he := (U ⊔ W).add_mem ((show U ≤ U ⊔ W from le_sup_left) h₁) ((show W ≤ U ⊔ W from le_sup_right) h₂)
      change v ∈ U ⊔ W
      simpa only [sub_add_cancel] using he
  have hdis : U ⊓ W = ⊥ := by
    apply le_antisymm _ bot_le
    intro v hv
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hv.2
    have he : L (c • v₀) = 0 := hker hv.1
    rw [map_smul,hL v₀ h₀,smul_eq_mul,mul_one] at he
    simp [he]
  have h := Submodule.finrank_sup_add_finrank_inf_eq U W
  rw [hspan,hdis,finrank_bot,add_zero,finrank_span_singleton hv₀] at h
  exact h.symm

abbrev SliwaSeventhFacet.Coordinate (K : ℕ) := Settings × Outcomes K

def SliwaSeventhFacet.deterministicMatrix {ι : Type*} {K : ℕ}
    (a : ι → Strategy K) : Matrix ι (Coordinate K) ℝ :=
  fun i mo => vertex (a i) mo.1 mo.2

noncomputable def SliwaSeventhFacet.deterministicEval {ι : Type*} {K : ℕ}
    (a : ι → Strategy K) : (Coordinate K → ℝ) →ₗ[ℝ] (ι → ℝ) :=
  (deterministicMatrix a).mulVecLin

private def flattenBehavior (K : ℕ) : Behavior K ≃ₗ[ℝ] (Coordinate K → ℝ) where
  toFun p i := p i.1 i.2
  invFun f m o := f (m,o)
  left_inv _ := rfl
  right_inv f := by funext i; cases i; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem SliwaSeventhFacet.vectorSpan_convexHull_vertex_rank {ι : Type*} [Fintype ι]
    [Nonempty ι] {K : ℕ} (a : ι → Strategy K) :
    Module.finrank ℝ (vectorSpan ℝ (convexHull ℝ (Set.range (fun i => vertex (a i)))))+1 =
      Module.finrank ℝ (LinearMap.range (deterministicEval a)) := by
  classical
  let s := Set.range (fun i => vertex (a i))
  let v := vertex (a (Classical.choice ‹Nonempty ι›))
  have hv : v ∈ s := ⟨_,rfl⟩
  have hn : ∀ u ∈ s, settingMass (0,0,0) u = 1 := by
    rintro u ⟨i,rfl⟩
    exact vertex_mass _ _
  change Module.finrank ℝ (vectorSpan ℝ (convexHull ℝ s))+1 = _
  rw [← direction_affineSpan,affineSpan_convexHull,direction_affineSpan,
    finrank_span_normalized _ s v hv hn]
  have hm : Submodule.map (flattenBehavior K).toLinearMap (Submodule.span ℝ s) =
      Submodule.span ℝ (Set.range (deterministicMatrix a).row) := by
    rw [Submodule.map_span]
    congr 1
    ext z
    constructor
    · rintro ⟨u,⟨i,rfl⟩,rfl⟩
      exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨vertex (a i),⟨i,rfl⟩,rfl⟩
  have he := (flattenBehavior K).ofSubmodules _ _ hm
  rw [he.finrank_eq,← Matrix.rank_eq_finrank_span_row]
  rfl

theorem SliwaSeventhFacet.facet_iff_evaluation {K : ℕ} (hK : 2 ≤ K) :
    (Module.finrank ℝ (vectorSpan ℝ (equalityFace K))+1 =
      Module.finrank ℝ (vectorSpan ℝ (localPolytope K))) ↔
    (Module.finrank ℝ (LinearMap.range (deterministicEval (Subtype.val : Saturator K → Strategy K)))+1 =
      Module.finrank ℝ (LinearMap.range (deterministicEval (id : Strategy K → Strategy K)))) := by
  classical
  let a := zeroStrategy K (by omega)
  have : Nonempty (Strategy K) := ⟨a⟩
  have : Nonempty (Saturator K) := ⟨⟨a,zeroStrategy_saturates K (by omega)⟩⟩
  have h₁ := vectorSpan_convexHull_vertex_rank (Subtype.val : Saturator K → Strategy K)
  have h₂ := vectorSpan_convexHull_vertex_rank (id : Strategy K → Strategy K)
  rw [← equalityFace_as_hull hK] at h₁
  change Module.finrank ℝ (vectorSpan ℝ (localPolytope K))+1 = _ at h₂
  omega
