import DistinctAxisCyclic

open scoped BigOperators
open SliwaSeventhFacet

theorem SliwaSeventhFacet.signedSettingSum_coordinates {K : ℕ} (a : CyclicStrategy K) :
    signedSettingSum (0,0,0) a = cyclicBase a ∧
    signedSettingSum (1,1,1) a = -cyclicOther a ∧
    signedSettingSum (1,0,0) a = cyclicBase a-(cyclicParties a).1 ∧
    signedSettingSum (0,1,0) a = cyclicBase a-(cyclicParties a).2.1 ∧
    signedSettingSum (0,0,1) a = cyclicBase a-(cyclicParties a).2.2 ∧
    signedSettingSum (0,1,1) a = -(cyclicOther a-(cyclicParties a).1) ∧
    signedSettingSum (1,0,1) a = -(cyclicOther a-(cyclicParties a).2.1) ∧
    signedSettingSum (1,1,0) a = -(cyclicOther a-(cyclicParties a).2.2) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    norm_num [signedSettingSum,cyclicBase,cyclicOther,cyclicParties] <;> abel

private theorem mixedResidue_cast {K : ℕ} [NeZero K] (x : ℤ) :
    (((x % (K:ℤ)).toNat : ℕ) : ZMod K) = (x : ZMod K) := by
  have hk : 0 < (K:ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne K)
  have hnon : 0 ≤ x % (K:ℤ) := Int.emod_nonneg _ hk.ne'
  rw [← Int.cast_natCast,Int.toNat_of_nonneg hnon,Int.emod_def]
  simp

private theorem base_cast {K : ℕ} [NeZero K] (a : Strategy K) :
    ((baseSum a).toNat : ZMod K) = cyclicBase (toCyclic a) := by
  rw [baseSum_as_cyclic,Int.toNat_natCast,ZMod.natCast_zmod_val]

private theorem other_cast {K : ℕ} [NeZero K] (a : Strategy K) :
    ((otherSum a).toNat : ZMod K) = cyclicOther (toCyclic a) := by
  rw [otherSum_as_cyclic,Int.toNat_natCast,ZMod.natCast_zmod_val]

private theorem mixed_cast {K : ℕ} [NeZero K] (a : Strategy K) (s : ℤ) :
    let u := mixedResidues (K := K) s (partySums a)
    let D := cyclicParties (toCyclic a)
    (u.1 : ZMod K) = s-D.1 ∧ (u.2.1 : ZMod K) = s-D.2.1 ∧ (u.2.2 : ZMod K) = s-D.2.2 := by
  simp only [mixedResidues,mixedResidue_cast,Int.cast_sub]
  rw [partySums_as_cyclic]
  simp

theorem SliwaSeventhFacet.eight_signed_sums_as_orbit {K : ℕ} [NeZero K]
    (ψ : Settings → ZMod K → ℝ) (a : Strategy K) :
    (∑ m : Settings, ψ m (signedSettingSum m (toCyclic a))) =
      signedOrbitValue (fun n => ψ (0,0,0) n) (fun n => ψ (1,1,1) (-(n:ZMod K)))
        (fun n => ψ (1,0,0) n) (fun n => ψ (0,1,0) n) (fun n => ψ (0,0,1) n)
        (fun n => ψ (0,1,1) (-(n:ZMod K))) (fun n => ψ (1,0,1) (-(n:ZMod K)))
        (fun n => ψ (1,1,0) (-(n:ZMod K))) a := by
  have hS := signedSettingSum_coordinates (toCyclic a)
  have hs : (baseSum a : ZMod K) = cyclicBase (toCyclic a) := by
    rw [baseSum_as_cyclic,Int.cast_natCast,ZMod.natCast_zmod_val]
  have ht : (otherSum a : ZMod K) = cyclicOther (toCyclic a) := by
    rw [otherSum_as_cyclic,Int.cast_natCast,ZMod.natCast_zmod_val]
  have hu := mixed_cast a (baseSum a)
  have hv := mixed_cast a (otherSum a)
  unfold signedOrbitValue trivialValue
  simp only [Fintype.sum_prod_type,Fin.sum_univ_two,hS.1,hS.2.1,hS.2.2.1,hS.2.2.2.1,
    hS.2.2.2.2.1,hS.2.2.2.2.2.1,hS.2.2.2.2.2.2.1,hS.2.2.2.2.2.2.2,
    base_cast,other_cast,hu.1,hu.2.1,hu.2.2,hv.1,hv.2.1,hv.2.2,hs,ht]
  ac_rfl

/-- The exact invariant deterministic evaluation kernel is spanned by the Bell slack. -/
theorem SliwaSeventhFacet.invariant_evaluation_trivial_kernel {K : ℕ} [NeZero K]
    (hK : 5 ≤ K) (w : Settings → (ZMod K × ZMod K × ZMod K) → ℝ)
    (hInv : ∀ h : Shift K, ∀ a : CyclicStrategy K,
      (∑ m : Settings, w m (cyclicObserve m (shiftCyclic h a))) = ∑ m : Settings, w m (cyclicObserve m a))
    (hSat : ∀ a : Saturator K, (∑ m : Settings, w m (cyclicObserve m (toCyclic a.val)))=0) :
    ∃ c : ℝ, ∀ a : Strategy K, (∑ m : Settings, w m (cyclicObserve m (toCyclic a))) =
      c*(bellValue (vertex a)-6*((K:ℝ)-1)) := by
  obtain ⟨ψ,hψ⟩ := invariant_evaluation_signed_sum w hInv
  have hSat' (a : Saturator K) := hSat a
  simp_rw [hψ,eight_signed_sums_as_orbit] at hSat'
  obtain ⟨c,hc⟩ := trivialOrbitKernel_real_Bell hK _ _ _ _ _ _ _ _ hSat'
  exact ⟨c,fun a => (hψ (toCyclic a)).trans ((eight_signed_sums_as_orbit ψ a).trans (hc a))⟩
