import AxisModeTransfer

open scoped BigOperators
open SliwaSeventhFacet

theorem SliwaSeventhFacet.sectorOrbit_diagonal_zero {K : ℕ} [NeZero K]
    (q : Triple (ZMod K)) (F : SectorSeq K)
    (hz : ∀ a : Saturator K, sectorOrbitValue q F (cyclicBase (toCyclic a.val))
      (cyclicOther (toCyclic a.val)) (cyclicParties (toCyclic a.val))=0)
    (e : Triple ℕ) (he : chartSum e<K) :
    distinctChart (cyclicChar q.1 1) (cyclicChar q.2.1 1) (cyclicChar q.2.2 1)
      (fun x => F.f x) (fun x => F.g x) (fun x => F.A x) (fun x => F.B x)
      (fun x => F.C x) (fun x => F.P x) (fun x => F.Q x) (fun x => F.R x) e=0 := by
  let s : ℤ := chartSum e
  let e' : Triple ℤ := (e.1,e.2.1,e.2.2)
  have hs : s<K := by dsimp [s]; exact_mod_cast he
  have hs₀ : 0 ≤ s := Int.natCast_nonneg _
  have he' : tripleTotal e'=s := by simp [e',s,chartSum,tripleTotal]
  obtain ⟨a,ha,hb,hc⟩ := diagonal_stratum_realized (K := K) s ⟨hs₀,hs⟩ e'
    ⟨Int.natCast_nonneg _,Int.natCast_nonneg _,Int.natCast_nonneg _⟩ he'
  have H₁ : cyclicBase (toCyclic a.val)=(s:ZMod K) := by
    rw [← ha,baseSum_as_cyclic,Int.cast_natCast,ZMod.natCast_zmod_val]
  have H₂ : cyclicOther (toCyclic a.val)=(s:ZMod K) := by
    rw [← hb,otherSum_as_cyclic,Int.cast_natCast,ZMod.natCast_zmod_val]
  have H₃ : cyclicParties (toCyclic a.val) = ((s:ZMod K)-e.1,(s:ZMod K)-e.2.1,(s:ZMod K)-e.2.2) := by
    rw [partySums_as_cyclic] at hc
    exact Prod.ext (by simpa [e',Int.cast_sub,Int.cast_natCast] using (congrArg (fun z : Triple ℤ => (z.1 : ZMod K)) hc))
      (Prod.ext (by simpa [e',Int.cast_sub,Int.cast_natCast] using (congrArg (fun z : Triple ℤ => (z.2.1 : ZMod K)) hc))
        (by simpa [e',Int.cast_sub,Int.cast_natCast] using (congrArg (fun z : Triple ℤ => (z.2.2 : ZMod K)) hc)))
  have h := hz a
  rw [H₁,H₂,H₃] at h
  simpa only [s,Int.cast_natCast,sectorOrbit_on_diagonal] using h

private theorem character_root_injective {K : ℕ} [NeZero K] :
    Function.Injective (fun q : ZMod K => cyclicChar q 1) := by
  intro a b h
  apply ZMod.injective_stdAddChar
  simpa [cyclicChar] using h

theorem SliwaSeventhFacet.sector_distinct_diagonal_normalForm {K : ℕ} [NeZero K] (hK : 6 ≤ K)
    (q : Triple (ZMod K)) (h₁ : q.1 ≠ q.2.1) (h₂ : q.1 ≠ q.2.2) (h₃ : q.2.1 ≠ q.2.2)
    (F : SectorSeq K)
    (hz : ∀ a : Saturator K, sectorOrbitValue q F (cyclicBase (toCyclic a.val))
      (cyclicOther (toCyclic a.val)) (cyclicParties (toCyclic a.val))=0) :
    ∃ G : SectorSeq K,
      (∀ s t d, sectorOrbitValue q G s t d = sectorOrbitValue q F s t d) ∧
      (∀ x ≠ 0, G.f x=0 ∧ G.g x=0) := by
  let a := cyclicChar q.1 1
  let b := cyclicChar q.2.1 1
  let c := cyclicChar q.2.2 1
  obtain ⟨α,β,h⟩ := distinctChart_diagonal_exponentials a b c
    (cyclicChar_ne_zero _ _) (cyclicChar_ne_zero _ _) (cyclicChar_ne_zero _ _)
    (fun he => h₁ (character_root_injective he))
    (fun he => h₂ (character_root_injective he))
    (fun he => h₃ (character_root_injective he))
    (fun x => F.f x) (fun x => F.g x) (fun x => F.A x) (fun x => F.B x) (fun x => F.C x)
    (fun x => F.P x) (fun x => F.Q x) (fun x => F.R x) (K-1)
    (fun e he => sectorOrbit_diagonal_zero q F hz e (by omega))
  refine ⟨moveDiagonalModes q F α β,moveDiagonalModes_value q F α β,?_⟩
  intro x hx
  have hlt := ZMod.val_lt x
  have hpos : 1 ≤ x.val := by
    by_contra! he
    have hzero : x.val=0 := by omega
    exact hx (by rw [← ZMod.natCast_zmod_val x,hzero,Nat.cast_zero])
  have hnat := h x.val hpos (by omega)
  have hr (r : ZMod K) : cyclicChar (-r) 1 = (cyclicChar r 1)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    simp only [cyclicChar,← AddChar.map_add_eq_mul]
    simp
  have hxpow (r : ZMod K) : cyclicChar r x = (cyclicChar r 1)^x.val := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    exact cyclicChar_nat r x.val
  rcases hnat with ⟨hf,hg⟩
  simp only [Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    ZMod.natCast_zmod_val] at hf hg
  simp only [moveDiagonalModes,frequencyExp,hxpow,hr]
  rw [hf,hg]
  simp [a,b,c,Matrix.vecHead,Matrix.vecTail]
