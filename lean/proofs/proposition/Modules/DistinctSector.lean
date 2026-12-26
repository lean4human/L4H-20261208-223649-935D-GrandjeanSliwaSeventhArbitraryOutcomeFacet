import DistinctBoundary

open scoped BigOperators
open SliwaSeventhFacet

theorem SliwaSeventhFacet.pulses_zero {K : ℕ} [NeZero K] (hK : 5≤K)
    (q : Triple (ZMod K)) (G : SectorSeq K) (hz : VanishesOnSaturators q G)
    (hf : ∀ x ≠ 0, G.f x=0 ∧ G.g x=0) (hl : ∀ x, x.val ≤ K-2 → AxisZero G x) :
    ∀ s t d, sectorOrbitValue q G s t d=0 := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := pulses_diagonal hK q G hz hf hl
  obtain ⟨hf₀,hA,hB,hC⟩ := pulses_boundary hK q G hz hf hl
  have hg₀ : G.g 0=0 := by simpa [hf₀] using h₀
  have hhigh : AxisZero G (-1) := ⟨hA,hB,hC,
    by simpa [hA] using h₁,by simpa [hB] using h₂,by simpa [hC] using h₃⟩
  have hdiag (x : ZMod K) : G.f x=0 ∧ G.g x=0 := by
    rcases eq_or_ne x 0 with rfl | h
    · exact ⟨hf₀,hg₀⟩
    · exact hf x h
  have haxis (x : ZMod K) : AxisZero G x := by
    by_cases h : x.val ≤ K-2
    · exact hl x h
    · have hx := ZMod.val_lt x
      have he : x.val=(-1:ZMod K).val := by
        have hn : (-(1:ZMod K)).val=K-1 := by
          simpa only [Nat.cast_one] using val_neg_nat_lt 1 (by decide) (show 1<K by omega)
        omega
      have he' := congrArg (fun n : ℕ => (n:ZMod K)) he
      rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val] at he'
      simpa only [he'] using hhigh
  intro s t d
  simp only [sectorOrbitValue,(hdiag _).1,(hdiag _).2,(haxis _).1,(haxis _).2.1,
    (haxis _).2.2.1,(haxis _).2.2.2.1,(haxis _).2.2.2.2.1,(haxis _).2.2.2.2.2,
    mul_zero,add_zero]

theorem SliwaSeventhFacet.sector_distinct_zero {K : ℕ} [NeZero K] (hK : 5≤K)
    (q : Triple (ZMod K)) (h₁ : q.1≠q.2.1) (h₂ : q.1≠q.2.2) (h₃ : q.2.1≠q.2.2)
    (F : SectorSeq K) (hz : VanishesOnSaturators q F) :
    ∀ s t d, d.1+d.2.1+d.2.2=s+t → sectorOrbitValue q F s t d=0 := by
  obtain ⟨G,hGF,hdiag,haxis⟩ := sector_distinct_pulses hK q h₁ h₂ h₃ F hz
  have hGz := hGF.vanishes hz
  intro s t d hd
  rw [← hGF s t d hd]
  exact pulses_zero hK q G hGz hdiag haxis s t d

theorem SliwaSeventhFacet.distinct_character_zero {K : ℕ} [NeZero K] (hK : 5≤K)
    (p : Shift K) (h₁ : p.1≠p.2) (h₂ : p.1≠0) (h₃ : p.2≠0)
    (w : Settings → ZMod K → ℂ)
    (hz : ∀ a : Saturator K,
      (∑ m : Settings, ∑ t : ZMod K, w m t * settingChar m (sectorFrequencyTuple p m t) (toCyclic a.val))=0) :
    ∀ a : CyclicStrategy K,
      (∑ m : Settings, ∑ t : ZMod K, w m t * settingChar m (sectorFrequencyTuple p m t) a)=0 := by
  have hF : VanishesOnSaturators (-p.1,-p.2,0) (sectorSeqOfCoefficients p w) := by
    intro a
    have ha := hz a
    rw [sector_modes_as_orbit] at ha
    exact (mul_eq_zero.mp ha).resolve_left (mul_ne_zero (cyclicChar_ne_zero _ _) (cyclicChar_ne_zero _ _))
  intro a
  rw [sector_modes_as_orbit, sector_distinct_zero hK (-p.1,-p.2,0)
    (by simpa using h₁) (by simpa using h₂) (by simpa using h₃) _ hF
    _ _ _ (cyclic_total a), mul_zero]
