import DistinctFiveSupport

open scoped BigOperators
open SliwaSeventhFacet

abbrev SliwaSeventhFacet.VanishesOnSaturators {K : ℕ} [NeZero K]
    (q : Triple (ZMod K)) (F : SectorSeq K) : Prop :=
  ∀ a : Saturator K, sectorOrbitValue q F (cyclicBase (toCyclic a.val))
    (cyclicOther (toCyclic a.val)) (cyclicParties (toCyclic a.val))=0

abbrev SliwaSeventhFacet.SectorSame {K : ℕ} [NeZero K] (q : Triple (ZMod K))
    (F G : SectorSeq K) : Prop :=
  ∀ s t d, d.1+d.2.1+d.2.2=s+t → sectorOrbitValue q F s t d=sectorOrbitValue q G s t d

abbrev SliwaSeventhFacet.AxisZero {K : ℕ} (F : SectorSeq K) (x : ZMod K) : Prop :=
  F.A x=0 ∧ F.B x=0 ∧ F.C x=0 ∧ F.P x=0 ∧ F.Q x=0 ∧ F.R x=0

theorem SliwaSeventhFacet.SectorSame.vanishes {K : ℕ} [NeZero K] {q : Triple (ZMod K)}
    {F G : SectorSeq K} (h : SectorSame q F G) (hz : VanishesOnSaturators q G) :
    VanishesOnSaturators q F := by
  intro a
  rw [h _ _ _ (cyclic_total (toCyclic a.val))]
  exact hz a

private theorem node_expansion (a b c : ℂ) (p₁ p₂ q₁ q₂ r₁ r₂ : ℂ) (e : Triple ℕ) :
    let x := e.1
    let y := e.2.1
    let z := e.2.2
    (∑ i : Fin 6, (![r₁,q₁,r₂,p₁,q₂,p₂] : Fin 6 → ℂ) i *
      evalMonomial (sixNodes a b c i) e) =
      c^y*b^z*(p₁*b^x+p₂*c^x)+c^x*a^z*(q₁*a^y+q₂*c^y)+
        b^x*a^y*(r₁*a^z+r₂*b^z) := by
  simp [Fin.sum_univ_succ,sixNodes,evalMonomial]
  ring

private theorem character_inj {K : ℕ} [NeZero K] :
    Function.Injective (fun q : ZMod K => cyclicChar q 1) := by
  intro a b h
  apply ZMod.injective_stdAddChar
  simpa [cyclicChar] using h

theorem SliwaSeventhFacet.sector_distinct_pulses {K : ℕ} [NeZero K] (hK : 5 ≤ K)
    (q : Triple (ZMod K)) (h₁ : q.1≠q.2.1) (h₂ : q.1≠q.2.2) (h₃ : q.2.1≠q.2.2)
    (F : SectorSeq K) (hz : VanishesOnSaturators q F) :
    ∃ G : SectorSeq K, SectorSame q G F ∧
      (∀ x ≠ 0, G.f x=0 ∧ G.g x=0) ∧ (∀ x, x.val ≤ K-2 → AxisZero G x) := by
  obtain ⟨H,hHF,hdiag⟩ := sector_distinct_diagonal_normalForm_five hK q h₁ h₂ h₃ F hz
  have hHz : VanishesOnSaturators q H := SectorSame.vanishes (fun s t d _ => hHF s t d) hz
  obtain ⟨A₁,A₂,B₁,B₂,C₁,C₂,P₁,P₂,Q₁,Q₂,R₁,R₂,haxes⟩ :=
    sector_distinct_axis_exp q h₁ h₂ h₃ H hdiag (sectorOrbit_diagonal_zero q H hHz)
  let G := moveAxisModes q H A₁ A₂ B₁ B₂ C₁ C₂
  have hGH : SectorSame q G H := moveAxisModes_value q H A₁ A₂ B₁ B₂ C₁ C₂
  have hGF : SectorSame q G F := fun s t d hd => (hGH s t d hd).trans (hHF s t d)
  have hGz := hGF.vanishes hz
  have hGdiag : ∀ x ≠ 0, G.f x=0 ∧ G.g x=0 := hdiag
  have hGaxis (x : ZMod K) (hx : x.val ≤ K-2) :
      G.A x=0 ∧ G.B x=0 ∧ G.C x=0 ∧
      G.P x=frequencyExp q.2.1 (P₁+B₂) x+frequencyExp q.2.2 (P₂+C₂) x ∧
      G.Q x=frequencyExp q.1 (Q₁+A₂) x+frequencyExp q.2.2 (Q₂+C₁) x ∧
      G.R x=frequencyExp q.1 (R₁+A₁) x+frequencyExp q.2.1 (R₂+B₁) x := by
    rcases haxes x hx with ⟨hA,hB,hC,hP,hQ,hR⟩
    simp only [G,moveAxisModes,hA,hB,hC,hP,hQ,hR,frequencyExp]
    exact ⟨by ring,by ring,by ring,by ring,by ring,by ring⟩
  let a := cyclicChar q.1 1
  let b := cyclicChar q.2.1 1
  let c := cyclicChar q.2.2 1
  let r : Fin 6 → ℂ := ![R₁+A₁,Q₁+A₂,R₂+B₁,P₁+B₂,Q₂+C₁,P₂+C₂]
  have hmoment (e : Triple ℕ) (he : 1 ≤ chartSum e) (he' : chartSum e ≤ 4)
      (hx : e.1 ≤ 2) (hy : e.2.1 ≤ 2) (hz' : e.2.2 ≤ 2) :
      ∑ i, r i*evalMonomial (sixNodes a b c i) e=0 := by
    have hpos : (chartSum e : ZMod K) ≠ 0 := by
      intro hh
      have hv := (val_zero_iff _).mpr hh
      rw [ZMod.val_natCast_of_lt (by omega)] at hv
      omega
    have hlow (m : ℕ) (hm : m ≤ 2) : (m : ZMod K).val ≤ K-2 := by
      rw [ZMod.val_natCast_of_lt (by omega)]
      omega
    have ha := hGaxis _ (hlow e.1 hx)
    have hb := hGaxis _ (hlow e.2.1 hy)
    have hc := hGaxis _ (hlow e.2.2 hz')
    have hchart := sectorOrbit_diagonal_zero q G hGz e (by omega)
    have hd := hGdiag _ hpos
    change distinctChart a b c (fun x => G.f x) (fun x => G.g x) (fun x => G.A x)
      (fun x => G.B x) (fun x => G.C x) (fun x => G.P x) (fun x => G.Q x) (fun x => G.R x) e=0
      at hchart
    simp only [distinctChart,hd.1,hd.2,ha.1,hb.2.1,hc.2.2.1,ha.2.2.2.1,hb.2.2.2.2.1,
      hc.2.2.2.2.2,zero_add,add_zero,mul_zero,frequencyExp,cyclicChar_nat] at hchart
    rw [show r = ![R₁+A₁,Q₁+A₂,R₂+B₁,P₁+B₂,Q₂+C₁,P₂+C₂] from rfl, node_expansion]
    exact hchart
  have hr := sixNodes_separated_box a b c (cyclicChar_ne_zero _ _) (cyclicChar_ne_zero _ _)
    (cyclicChar_ne_zero _ _) (fun he => h₁ (character_inj he)) (fun he => h₂ (character_inj he))
    (fun he => h₃ (character_inj he)) r hmoment
  have hR₁ : R₁+A₁=0 := congrFun hr 0
  have hQ₁ : Q₁+A₂=0 := congrFun hr 1
  have hR₂ : R₂+B₁=0 := congrFun hr 2
  have hP₁ : P₁+B₂=0 := congrFun hr 3
  have hQ₂ : Q₂+C₁=0 := congrFun hr 4
  have hP₂ : P₂+C₂=0 := congrFun hr 5
  exact ⟨G,hGF,hGdiag,fun x hx => by
    simpa only [hR₁,hQ₁,hR₂,hP₁,hQ₂,hP₂,frequencyExp,zero_mul,zero_add] using hGaxis x hx⟩
