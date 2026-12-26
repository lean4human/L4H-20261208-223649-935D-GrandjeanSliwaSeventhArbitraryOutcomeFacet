import OffsetNormalization

open scoped BigOperators
open SliwaSeventhFacet

theorem SliwaSeventhFacet.nonconstant_sector_zero {K : ℕ} [NeZero K] (hK : 5≤K)
    (u v w : ZMod K) (hne : ¬ (u=v ∧ v=w)) (F : SectorSeq K)
    (hs : VanishesOnSaturators (u,v,w) F) :
    ∀ s t d, d.1+d.2.1+d.2.2=s+t → sectorOrbitValue (u,v,w) F s t d=0 := by
  by_cases hvw : v=w
  · subst w
    exact repeated_after_shift hK u v (fun he => hne ⟨he,rfl⟩) F hs
  by_cases huw : u=w
  · subst w
    have hs₁ : VanishesOnSaturators (v,u,u) (rotateSector F) := @rotateSector_vanishes K _ (u,v,u) F hs
    have h₁ := repeated_after_shift hK v u hvw (rotateSector F) hs₁
    exact sector_rotated_zero (u,v,u) F h₁
  by_cases huv : u=v
  · subst v
    have hs₁ : VanishesOnSaturators (u,w,u) (rotateSector F) := @rotateSector_vanishes K _ (u,u,w) F hs
    have hs₂ : VanishesOnSaturators (w,u,u) (rotateSector (rotateSector F)) := @rotateSector_vanishes K _ (u,w,u) (rotateSector F) hs₁
    have h₂ := repeated_after_shift hK w u (Ne.symm huw) (rotateSector (rotateSector F)) hs₂
    have h₁ := sector_rotated_zero (u,w,u) (rotateSector F) h₂
    exact sector_rotated_zero (u,u,w) F h₁
  exact sector_distinct_zero hK (u,v,w) huv huw hvw F hs

theorem SliwaSeventhFacet.nontrivial_character_zero {K : ℕ} [NeZero K] (hK : 5≤K)
    (p : Shift K) (hp : p≠0) (w : Settings → ZMod K → ℂ)
    (hz : ∀ a : Saturator K,
      (∑ m : Settings, ∑ t : ZMod K, w m t * settingChar m (sectorFrequencyTuple p m t) (toCyclic a.val))=0) :
    ∀ a : CyclicStrategy K,
      (∑ m : Settings, ∑ t : ZMod K, w m t * settingChar m (sectorFrequencyTuple p m t) a)=0 := by
  have hn : ¬ (-p.1 = -p.2 ∧ -p.2=0) := by
    rintro ⟨h₁,h₂⟩
    rw [h₂] at h₁
    exact hp (Prod.ext (neg_eq_zero.mp h₁) (neg_eq_zero.mp h₂))
  have hF : VanishesOnSaturators (-p.1,-p.2,0) (sectorSeqOfCoefficients p w) := by
    intro a
    have ha := hz a
    rw [sector_modes_as_orbit] at ha
    exact (mul_eq_zero.mp ha).resolve_left (mul_ne_zero (cyclicChar_ne_zero _ _) (cyclicChar_ne_zero _ _))
  intro a
  rw [sector_modes_as_orbit,nonconstant_sector_zero hK (-p.1) (-p.2) 0 hn _ hF
    _ _ _ (cyclic_total a),mul_zero]
