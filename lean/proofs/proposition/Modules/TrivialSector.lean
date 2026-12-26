import SignedSettingCoordinates

open scoped BigOperators
open SliwaSeventhFacet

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

private def outputsFromCyclic {K : ℕ} [NeZero K] (o : ZMod K × ZMod K × ZMod K) : Outcomes K :=
  (⟨o.1.val,ZMod.val_lt _⟩,⟨o.2.1.val,ZMod.val_lt _⟩,⟨o.2.2.val,ZMod.val_lt _⟩)

private theorem output_conversion {K : ℕ} [NeZero K] (m : Settings) (a : CyclicStrategy K) :
    outputsFromCyclic (cyclicObserve m a) =
      ((fromCyclic a).1 m.1,(fromCyclic a).2.1 m.2.1,(fromCyclic a).2.2 m.2.2) := rfl

/-- The invariant part of the actual real restriction kernel is the line generated
by the original Bell slack for every K at least five. -/
theorem SliwaSeventhFacet.trivial_sector_of_restriction {K : ℕ} [NeZero K] (hK : 5 ≤ K)
    (f : LinearMap.range (deterministicEval (id : Strategy K → Strategy K)))
    (hInv : ∀ h : Shift K, ∀ a : CyclicStrategy K,
      f.val (fromCyclic (shiftCyclic h a)) = f.val (fromCyclic a))
    (hSat : f ∈ LinearMap.ker (saturationRestriction K)) :
    ∃ c : ℝ, ∀ a : Strategy K, f.val a = c*(bellValue (vertex a)-6*((K:ℝ)-1)) := by
  obtain ⟨w,hw⟩ := f.property
  let W (m : Settings) (o : ZMod K × ZMod K × ZMod K) := w (m,outputsFromCyclic o)
  have he (a : CyclicStrategy K) :
      f.val (fromCyclic a) = ∑ m : Settings, W m (cyclicObserve m a) := by
    rw [← hw,evaluation_eight_terms]
    simp only [W,output_conversion]
  have hinv (h : Shift K) (a : CyclicStrategy K) :
      (∑ m : Settings, W m (cyclicObserve m (shiftCyclic h a))) =
        ∑ m : Settings, W m (cyclicObserve m a) := by
    rw [← he,← he]
    exact hInv h a
  have hsat (a : Saturator K) : (∑ m : Settings, W m (cyclicObserve m (toCyclic a.val)))=0 := by
    rw [← he,fromCyclic_toCyclic]
    exact congrFun (LinearMap.mem_ker.mp hSat) a
  obtain ⟨c,hc⟩ := invariant_evaluation_trivial_kernel hK W hinv hsat
  exact ⟨c,fun a => by rw [← hc,← he,fromCyclic_toCyclic]⟩
