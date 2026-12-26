import EvaluationFourier

open scoped BigOperators
open SliwaSeventhFacet

private noncomputable def charPart {K : ℕ} [NeZero K]
    (w : Settings → Triple (ZMod K) → ℂ) (p : Shift K) (a : CyclicStrategy K) : ℂ :=
  ∑ m : Settings, ∑ t : ZMod K,
    w m (sectorFrequencyTuple p m t)*settingChar m (sectorFrequencyTuple p m t) a

private theorem charPart_shift {K : ℕ} [NeZero K] (w : Settings → Triple (ZMod K) → ℂ)
    (p h : Shift K) (a : CyclicStrategy K) :
    charPart w p (shiftCyclic h a)=shiftCharacter p h*charPart w p a := by
  simp only [charPart,settingChar_shift,sectorFrequencyTuple_spec,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro t _
  ring

private theorem charPart_projection {K : ℕ} [NeZero K]
    (w : Settings → Triple (ZMod K) → ℂ) (p : Shift K) (a : CyclicStrategy K) :
    characterProjection p (fun a => ∑ q : Shift K, charPart w q a) a=charPart w p a := by
  rw [characterProjection_sum]
  simp only [characterProjection_scalar p _ _ (charPart_shift w _),Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]

theorem SliwaSeventhFacet.setting_evaluation_invariant {K : ℕ} [NeZero K] (hK : 5≤K)
    (W : Settings → Triple (ZMod K) → ℂ)
    (hz : ∀ a : CyclicStrategy K, cyclicSaturates a → (∑ m, W m (cyclicObserve m a))=0)
    (h : Shift K) (a : CyclicStrategy K) :
    (∑ m, W m (cyclicObserve m (shiftCyclic h a))) = ∑ m, W m (cyclicObserve m a) := by
  obtain ⟨w,hw⟩ := setting_table_expansion W
  have he (x : CyclicStrategy K) :
      (∑ m, W m (cyclicObserve m x))=∑ p, charPart w p x := by
    rw [hw,setting_expansion_sectors]
    rfl
  have hvan (p : Shift K) (hp : p≠0) (x : CyclicStrategy K) : charPart w p x=0 := by
    apply nontrivial_character_zero hK p hp
    intro b
    change charPart w p (toCyclic b.val)=0
    rw [← charPart_projection]
    apply characterProjection_zero_on_saturators p
    · intro y hy
      rw [← he]
      exact hz y hy
    · simpa only [cyclicSaturates,fromCyclic_toCyclic] using b.property
  have hz' (x : CyclicStrategy K) : (∑ p : Shift K, charPart w p x)=charPart w 0 x := by
    rw [Finset.sum_eq_single 0]
    · intro p _ hp
      exact hvan p hp x
    · simp
  rw [he,he,hz',hz',charPart_shift]
  simp [shiftCharacter,cyclicChar]

private theorem evaluation_eight_terms {K : ℕ} (c : Coordinate K → ℝ) (a : Strategy K) :
    deterministicEval (id : Strategy K → Strategy K) c a =
      ∑ m : Settings, c (m,(a.1 m.1,a.2.1 m.2.1,a.2.2 m.2.2)) := by
  classical
  change (∑ mo : Coordinate K, vertex a mo.1 mo.2 * c mo) = _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro m _
  let o : Outcomes K := (a.1 m.1,a.2.1 m.2.1,a.2.2 m.2.2)
  have h (p : Outcomes K) : vertex a m p = if p=o then 1 else 0 := by
    have hh : (a.1 m.1 = p.1 ∧ a.2.1 m.2.1 = p.2.1 ∧ a.2.2 m.2.2 = p.2.2) ↔ p=o := by
      constructor
      · intro h
        exact Prod.ext h.1.symm (Prod.ext h.2.1.symm h.2.2.symm)
      · rintro rfl
        exact ⟨rfl,rfl,rfl⟩
    simp [vertex,hh]
  simp only [h,ite_mul,zero_mul,one_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rfl

theorem SliwaSeventhFacet.facet_large_K {K : ℕ} (hK : 5≤K) :
    Module.finrank ℝ (vectorSpan ℝ (equalityFace K))+1 =
      Module.finrank ℝ (vectorSpan ℝ (localPolytope K)) := by
  let : NeZero K := ⟨by omega⟩
  have hK₂ : 2≤K := by omega
  rw [facet_iff_restriction_kernel hK₂]
  have hInv (f : LinearMap.range (deterministicEval (id : Strategy K → Strategy K)))
      (hf : f ∈ LinearMap.ker (saturationRestriction K)) (h : Shift K) (a : CyclicStrategy K) :
      f.val (fromCyclic (shiftCyclic h a))=f.val (fromCyclic a) := by
    obtain ⟨w,hw⟩ := f.property
    let W (m : Settings) (o : Triple (ZMod K)) :=
      (w (m,⟨o.1.val,ZMod.val_lt _⟩,⟨o.2.1.val,ZMod.val_lt _⟩,⟨o.2.2.val,ZMod.val_lt _⟩):ℂ)
    have he (a : CyclicStrategy K) :
        (f.val (fromCyclic a):ℂ)=∑ m : Settings, W m (cyclicObserve m a) := by
      rw [← hw,evaluation_eight_terms,Complex.ofReal_sum]
      rfl
    have hv (x : CyclicStrategy K) (hx : cyclicSaturates x) :
        (∑ m : Settings, W m (cyclicObserve m x))=0 := by
      rw [← he]
      have hh := congrFun (LinearMap.mem_ker.mp hf) ⟨fromCyclic x,hx⟩
      change f.val (fromCyclic x)=0 at hh
      rw [hh,Complex.ofReal_zero]
    apply Complex.ofReal_injective
    rw [he,he]
    exact setting_evaluation_invariant hK W hv h a
  let L : (LinearMap.ker (saturationRestriction K)) →ₗ[ℝ] ℝ :=
    { toFun := fun f => f.val.val (strictStrategy K hK₂)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hL : Function.Injective L := by
    intro x y hxy
    have hsub : L (x-y)=0 := by
      change x.val.val (strictStrategy K hK₂) - y.val.val (strictStrategy K hK₂) = 0
      exact sub_eq_zero.mpr hxy
    suffices hh : x-y=0 from sub_eq_zero.mp hh
    let f := x-y
    change f=0
    have hLf : L f=0 := hsub
    obtain ⟨c,hc⟩ := trivial_sector_of_restriction hK f.val (hInv f.val f.property) f.property
    have hstrict := strictStrategy_slack hK₂
    have h0 : c*(bellValue (vertex (strictStrategy K hK₂))-6*((K:ℝ)-1))=0 :=
      (hc (strictStrategy K hK₂)).symm.trans hLf
    have hc0 := (mul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr hstrict.ne')
    apply Subtype.ext
    apply Subtype.ext
    funext x
    simpa [hc0] using hc x
  have hh := LinearMap.finrank_le_finrank_of_injective hL
  rw [Module.finrank_self] at hh
  exact le_antisymm hh (restriction_kernel_positive hK₂)
