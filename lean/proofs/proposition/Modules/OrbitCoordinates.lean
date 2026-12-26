import CharacterProjection

open SliwaSeventhFacet

theorem SliwaSeventhFacet.cyclic_coordinates_realized {K : ℕ} (s t : ZMod K)
    (d : ZMod K × ZMod K × ZMod K) (he : d.1+d.2.1+d.2.2=s+t) :
    ∃ a : CyclicStrategy K, cyclicBase a = s ∧ cyclicOther a = t ∧ cyclicParties a = d := by
  let a : CyclicStrategy K :=
    (fun x => if x=0 then s else d.1-s,fun x => if x=0 then 0 else d.2.1,
      fun x => if x=0 then 0 else d.2.2)
  refine ⟨a,?_,?_,?_⟩
  · simp [a,cyclicBase]
  · simp [a,cyclicOther]
    linear_combination he
  · simp [a,cyclicParties]

theorem SliwaSeventhFacet.cyclic_orbit_iff {K : ℕ} (a b : CyclicStrategy K) :
    (∃ h : Shift K, shiftCyclic h a = b) ↔
      cyclicBase a = cyclicBase b ∧ cyclicOther a = cyclicOther b ∧ cyclicParties a = cyclicParties b := by
  constructor
  · rintro ⟨h,rfl⟩
    obtain ⟨hs,ht,hd⟩ := shiftCyclic_invariants h a
    exact ⟨hs.symm,ht.symm,hd.symm⟩
  · rintro ⟨hs,_,hd⟩
    let h : Shift K := (b.1 0-a.1 0,b.2.1 0-a.2.1 0)
    refine ⟨h,?_⟩
    have eqA := congrArg Prod.fst hd
    have eqB := congrArg (fun t => t.2.1) hd
    have eqC := congrArg (fun t => t.2.2) hd
    simp only [cyclicParties] at eqA eqB eqC
    unfold cyclicBase at hs
    have htwo (x : Fin 2) : x=0 ∨ x=1 := by omega
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> funext x <;>
      rcases htwo x with rfl | rfl <;> simp [shiftCyclic,shiftSite,h]
    · linear_combination eqA
    · linear_combination eqB
    · linear_combination hs
    · linear_combination eqC - hs

theorem SliwaSeventhFacet.residue_orbit_realized {K : ℕ} [NeZero K] (s t : ℤ)
    (d : ℤ × ℤ × ℤ) (hs : 0 ≤ s ∧ s < K) (ht : 0 ≤ t ∧ t < K)
    (hd₁ : 0 ≤ d.1 ∧ d.1 < K) (hd₂ : 0 ≤ d.2.1 ∧ d.2.1 < K)
    (hd₃ : 0 ≤ d.2.2 ∧ d.2.2 < K)
    (hcongr : tripleTotal d ≡ s+t [ZMOD (K : ℤ)]) :
    ∃ a : Strategy K, baseSum a = s ∧ otherSum a = t ∧ partySums a = d := by
  have he : (d.1 : ZMod K)+(d.2.1 : ZMod K)+(d.2.2 : ZMod K) = (s : ZMod K)+(t : ZMod K) := by
    have hc := (ZMod.intCast_eq_intCast_iff _ _ _).mpr hcongr
    simpa only [tripleTotal,Int.cast_add] using hc
  obtain ⟨a,ha,hb,hc⟩ := cyclic_coordinates_realized (s : ZMod K) (t : ZMod K)
    ((d.1 : ZMod K),(d.2.1 : ZMod K),(d.2.2 : ZMod K)) he
  refine ⟨fromCyclic a,?_,?_,?_⟩
  · rw [baseSum_as_cyclic,toCyclic_fromCyclic,ha,ZMod.val_intCast,Int.emod_eq_of_lt hs.1 hs.2]
  · rw [otherSum_as_cyclic,toCyclic_fromCyclic,hb,ZMod.val_intCast,Int.emod_eq_of_lt ht.1 ht.2]
  · rw [partySums_as_cyclic,toCyclic_fromCyclic,hc]
    simp only [ZMod.val_intCast,Int.emod_eq_of_lt hd₁.1 hd₁.2,Int.emod_eq_of_lt hd₂.1 hd₂.2,
      Int.emod_eq_of_lt hd₃.1 hd₃.2]
