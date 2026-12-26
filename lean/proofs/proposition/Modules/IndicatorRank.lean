import IndicatorBasis

open scoped BigOperators
open SliwaSeventhFacet

private theorem indicators_total {K : ℕ} (x : Fin 2) :
    (∑ a : Fin K, siteIndicator x a) = (1 : Site K → ℝ) := by
  classical
  funext v
  simp only [Finset.sum_apply,siteIndicator,Pi.one_apply]
  simp [eq_comm]

private theorem site_spans {K : ℕ} :
    Submodule.span ℝ (Set.range (siteColumn (K := K))) =
      Submodule.span ℝ (Set.range fun xa : Fin 2 × Fin K => siteIndicator xa.1 xa.2) := by
  classical
  apply le_antisymm <;> rw [Submodule.span_le]
  · rintro _ ⟨i,rfl⟩
    cases i with
    | none =>
      change (1 : Site K → ℝ) ∈ _
      rw [← indicators_total (K := K) 0]
      exact Submodule.sum_mem _ (fun a _ => Submodule.subset_span ⟨(0,a),rfl⟩)
    | some xa => exact Submodule.subset_span ⟨(xa.1,xa.2.val),rfl⟩
  · rintro _ ⟨⟨x,a⟩,rfl⟩
    by_cases ha : a.val = 0
    · let T := Finset.univ.erase a
      have ht : (∑ b ∈ T, siteIndicator x b)+siteIndicator x a = (1 : Site K → ℝ) := by
        rw [Finset.sum_erase_add _ _ (Finset.mem_univ a),indicators_total]
      change siteIndicator x a ∈ _
      have he : siteIndicator x a = 1 - ∑ b ∈ T, siteIndicator x b :=
        eq_sub_of_add_eq ((add_comm (siteIndicator x a) _).trans ht)
      rw [he]
      apply Submodule.sub_mem
      · exact Submodule.subset_span ⟨none,rfl⟩
      · apply Submodule.sum_mem
        intro b hb
        have hb' : b.val ≠ 0 := by
          intro hz
          exact (Finset.ne_of_mem_erase hb) (Fin.ext (hz.trans ha.symm))
        exact Submodule.subset_span ⟨some (x,⟨b,hb'⟩),rfl⟩
    · exact Submodule.subset_span ⟨some (x,⟨a,ha⟩),rfl⟩

private def prodFun {X Y : Type*} (f : X → ℝ) (g : Y → ℝ) : X × Y → ℝ :=
  fun z => f z.1*g z.2

private def leftProd {X Y : Type*} (g : Y → ℝ) : (X → ℝ) →ₗ[ℝ] (X × Y → ℝ) where
  toFun f := prodFun f g
  map_add' f h := by funext z; exact add_mul (f z.1) (h z.1) _
  map_smul' c f := by funext z; exact mul_assoc c (f z.1) _

private def rightProd {X Y : Type*} (f : X → ℝ) : (Y → ℝ) →ₗ[ℝ] (X × Y → ℝ) where
  toFun g := prodFun f g
  map_add' g h := by funext z; exact mul_add (f z.1) (g z.2) _
  map_smul' c g := by funext z; exact mul_left_comm (f z.1) c (g z.2)

private theorem prodFun_span_mono {ι κ ι' κ' X Y : Type*}
    (f : ι → X → ℝ) (g : κ → Y → ℝ) (F : ι' → X → ℝ) (G : κ' → Y → ℝ)
    (hf : Submodule.span ℝ (Set.range f) ≤ Submodule.span ℝ (Set.range F))
    (hg : Submodule.span ℝ (Set.range g) ≤ Submodule.span ℝ (Set.range G)) :
    Submodule.span ℝ (Set.range fun i : ι × κ => prodFun (f i.1) (g i.2)) ≤
      Submodule.span ℝ (Set.range fun i : ι' × κ' => prodFun (F i.1) (G i.2)) := by
  let W := Submodule.span ℝ (Set.range fun i : ι' × κ' => prodFun (F i.1) (G i.2))
  have hG (j : κ') : Submodule.span ℝ (Set.range F) ≤ W.comap (leftProd (G j)) :=
    by
      rw [Submodule.span_le]
      rintro _ ⟨i,rfl⟩
      exact Submodule.subset_span ⟨(i,j),rfl⟩
  have hF (i : ι) : Submodule.span ℝ (Set.range G) ≤ W.comap (rightProd (f i)) := by
    rw [Submodule.span_le]
    rintro _ ⟨j,rfl⟩
    exact hG j (hf (Submodule.subset_span ⟨i,rfl⟩))
  rw [Submodule.span_le]
  rintro _ ⟨⟨i,j⟩,rfl⟩
  exact hF i (hg (Submodule.subset_span ⟨j,rfl⟩))

private def settingsOutcomesEquiv (K : ℕ) : Coordinate K ≃ (Fin 2 × Fin K) ×
    (Fin 2 × Fin K) × (Fin 2 × Fin K) where
  toFun c := ((c.1.1,c.2.1),(c.1.2.1,c.2.2.1),(c.1.2.2,c.2.2.2))
  invFun c := ((c.1.1,c.2.1.1,c.2.2.1),(c.1.2,c.2.1.2,c.2.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

theorem SliwaSeventhFacet.evalRange_indicator {K : ℕ} :
    LinearMap.range (deterministicEval (id : Strategy K → Strategy K)) =
      Submodule.span ℝ (Set.range (productColumn (K := K))) := by
  let v (c : Coordinate K) : Strategy K → ℝ := fun a => vertex a c.1 c.2
  let w : ((Fin 2 × Fin K) × (Fin 2 × Fin K) × (Fin 2 × Fin K)) → Strategy K → ℝ :=
    fun i => prodFun (siteIndicator i.1.1 i.1.2)
      (prodFun (siteIndicator i.2.1.1 i.2.1.2) (siteIndicator i.2.2.1 i.2.2.2))
  change LinearMap.range (deterministicMatrix (id : Strategy K → Strategy K)).mulVecLin = _
  rw [Matrix.range_mulVecLin]
  change Submodule.span ℝ (Set.range v) = _
  have hw : Set.range v = Set.range w := by
    have h (c : Coordinate K) : v c = w (settingsOutcomesEquiv K c) := by
      funext a
      exact vertex_factorization a c.1 c.2
    ext z
    constructor
    · rintro ⟨c,rfl⟩
      exact ⟨_,(h c).symm⟩
    · rintro ⟨c,rfl⟩
      exact ⟨(settingsOutcomesEquiv K).symm c,by rw [h,Equiv.apply_symm_apply]⟩
  rw [hw]
  let f : SiteIndex K → Site K → ℝ := siteColumn
  let g (i : Fin 2 × Fin K) : Site K → ℝ := siteIndicator i.1 i.2
  have h : Submodule.span ℝ (Set.range f) = Submodule.span ℝ (Set.range g) := site_spans
  let F (i : SiteIndex K × SiteIndex K) := prodFun (f i.1) (f i.2)
  let G (i : (Fin 2 × Fin K) × (Fin 2 × Fin K)) := prodFun (g i.1) (g i.2)
  have h₂ : Submodule.span ℝ (Set.range F) = Submodule.span ℝ (Set.range G) :=
    le_antisymm (prodFun_span_mono f f g g h.le h.le) (prodFun_span_mono g g f f h.ge h.ge)
  change Submodule.span ℝ (Set.range fun i : (Fin 2 × Fin K) × _ => prodFun (g i.1) (G i.2)) =
    Submodule.span ℝ (Set.range fun i : SiteIndex K × _ => prodFun (f i.1) (F i.2))
  exact le_antisymm (prodFun_span_mono g G f F h.ge h₂.ge) (prodFun_span_mono f F g G h.le h₂.le)

theorem SliwaSeventhFacet.productIndex_card {K : ℕ} (hK : 0 < K) :
    Fintype.card (ProductIndex K) = (2*K-1)^3 := by
  classical
  let z : Fin K := ⟨0,hK⟩
  have hz : Fintype.card {o : Fin K // o.val ≠ 0} = K-1 := by
    let e : {o : Fin K // o.val ≠ 0} ≃ {o : Fin K // o ≠ z} :=
      Equiv.subtypeEquivRight (fun o => ⟨fun h e => h (congrArg Fin.val e),fun h e => h (Fin.ext e)⟩)
    rw [Fintype.card_congr e]
    rw [Fintype.card_subtype_compl]
    simp
  simp only [Fintype.card_prod,Fintype.card_option,Fintype.card_fin,hz]
  have he : 2*(K-1)+1 = 2*K-1 := by omega
  rw [he]
  ring

theorem SliwaSeventhFacet.local_evaluation_dimension {K : ℕ} (hK : 0 < K) :
    Module.finrank ℝ (LinearMap.range (deterministicEval (id : Strategy K → Strategy K))) =
      (2*K-1)^3 := by
  rw [evalRange_indicator,finrank_span_eq_card (productColumn_independent hK),productIndex_card hK]
