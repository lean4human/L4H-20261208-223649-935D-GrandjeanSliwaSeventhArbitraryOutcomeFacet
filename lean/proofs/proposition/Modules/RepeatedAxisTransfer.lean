import RepeatedAxisRecurrence

open SliwaSeventhFacet

structure SliwaSeventhFacet.RepeatedAxisCoeffs where
  A : ℂ
  P : ℂ
  B₀ : ℂ
  B₁ : ℂ
  C₀ : ℂ
  C₁ : ℂ
  Q₀ : ℂ
  Q₁ : ℂ
  R₀ : ℂ
  R₁ : ℂ

theorem SliwaSeventhFacet.repeated_axis_coeffs {K : ℕ} [NeZero K] (hK : 5≤K)
    (q : ZMod K) (hq : q≠0) (G : SectorSeq K) (hz : ZeroOnDiagonal (q,0,0) G)
    (hd : ∀ x ≠ 0, G.f x=0 ∧ G.g x=0) :
    ∃ r : RepeatedAxisCoeffs, ∀ x : ZMod K, x.val≤K-2 →
      G.A x=r.A ∧ G.P x=r.P ∧
      G.B x=r.B₀+r.B₁*cyclicChar q x ∧ G.C x=r.C₀+r.C₁*cyclicChar q x ∧
      G.Q x=r.Q₀+r.Q₁*cyclicChar q x ∧ G.R x=r.R₀+r.R₁*cyclicChar q x := by
  let y := cyclicChar q 1
  have hy : y≠0 := cyclicChar_ne_zero _ _
  have chz (x : ZMod K) : cyclicChar 0 x=1 := by simp [cyclicChar]
  have hy₁ : y≠1 := by
    intro h
    apply hq
    apply ZMod.injective_stdAddChar
    have he : cyclicChar q 1=cyclicChar (0:ZMod K) 1 := by rw [chz]; exact h
    simpa [cyclicChar] using he
  have hz' (e : Triple ℕ) (he : chartSum e≤K-1) :
      distinctChart y 1 1 (fun x => G.f x) (fun x => G.g x) (fun x => G.A x) (fun x => G.B x)
        (fun x => G.C x) (fun x => G.P x) (fun x => G.Q x) (fun x => G.R x) e=0 := by
    simpa only [chz,y] using hz e (by omega)
  have hPos (j : ℕ) (hj : 1 ≤ j) (hN : j≤K-1) : (j:ZMod K)≠0 := by
    intro he
    have hv := (val_zero_iff _).mpr he
    rw [ZMod.val_natCast_of_lt (by omega)] at hv
    omega
  have hf (j : ℕ) (hj : 1 ≤ j) (hN : j≤K-1) := (hd _ (hPos j hj hN)).1
  have hg (j : ℕ) (hj : 1 ≤ j) (hN : j≤K-1) := (hd _ (hPos j hj hN)).2
  have hfirst (x : ZMod K) (hx : x.val≤K-2) : G.A x=G.A 0 ∧ G.P x=G.P 0 := by
    have h := repeated_axis_first_constant y hy hy₁ _ _ _ _ _ _ _ _ (K-1) (by omega)
      hf hg hz' x.val (by omega)
    simpa only [ZMod.natCast_zmod_val,Nat.cast_zero] using h
  have hrest (i : ℕ) (hi : i+2≤K-2) :=
    repeated_axes_other y hy₁ _ _ _ _ _ _ _ _ (K-1) hf hg hz' i (by omega)
  have hexp (f : ZMod K → ℂ) (hr : ∀ i, i+2≤K-2 → axisQuadratic 1 y (fun n => f n) i=0) :
      ∃ c d : ℂ, ∀ x : ZMod K, x.val≤K-2 → f x=c+d*cyclicChar q x := by
    obtain ⟨d,c,h⟩ := quadratic_interpolation 1 y (Ne.symm hy₁) (fun n => f n) (K-2) hr
    refine ⟨d,c,fun x hx => ?_⟩
    have he := h x.val hx
    rw [ZMod.natCast_zmod_val,one_pow,mul_one] at he
    rw [cyclicChar_at_val]
    exact he
  obtain ⟨B₀,B₁,hB⟩ := hexp G.B (fun i hi => (hrest i hi).1)
  obtain ⟨C₀,C₁,hC⟩ := hexp G.C (fun i hi => (hrest i hi).2.2.1)
  obtain ⟨Q₀,Q₁,hQ⟩ := hexp G.Q (fun i hi => (hrest i hi).2.1)
  obtain ⟨R₀,R₁,hR⟩ := hexp G.R (fun i hi => (hrest i hi).2.2.2)
  refine ⟨⟨G.A 0,G.P 0,B₀,B₁,C₀,C₁,Q₀,Q₁,R₀,R₁⟩,fun x hx => ?_⟩
  exact ⟨(hfirst x hx).1,(hfirst x hx).2,hB x hx,hC x hx,hQ x hx,hR x hx⟩

noncomputable def SliwaSeventhFacet.removeRepeatedAxes {K : ℕ} [NeZero K] (q : ZMod K)
    (G : SectorSeq K) (r : RepeatedAxisCoeffs) : SectorSeq K where
  f := G.f
  g := G.g
  A x := G.A x-r.A
  P x := G.P x-r.P
  B x := G.B x-(r.B₀+r.B₁*cyclicChar q x)
  C x := G.C x-(r.C₀+r.C₁*cyclicChar q x)
  Q x := G.Q x-(r.Q₀+r.Q₁*cyclicChar q x)
  R x := G.R x-(r.R₀+r.R₁*cyclicChar q x)

theorem SliwaSeventhFacet.removeRepeatedAxes_value {K : ℕ} [NeZero K] (q : ZMod K)
    (G : SectorSeq K) (r : RepeatedAxisCoeffs) (s t : ZMod K) (d : Triple (ZMod K))
    (hd : d.1+d.2.1+d.2.2=s+t) :
    sectorOrbitValue (q,0,0) G s t d -
      sectorOrbitValue (q,0,0) (removeRepeatedAxes q G r) s t d =
    r.P+r.B₀+r.C₀+(r.B₁+r.R₀)*cyclicChar q (s-d.2.1)+
      (r.C₁+r.Q₀)*cyclicChar q (s-d.2.2)+(r.A+r.Q₁+r.R₁)*cyclicChar q d.1 := by
  have chz (x : ZMod K) : cyclicChar 0 x=1 := by simp [cyclicChar]
  have hQ : d.1-(t-d.2.1)=s-d.2.2 := by linear_combination hd
  have hR : d.1-(t-d.2.2)=s-d.2.1 := by linear_combination hd
  have hQ' := cyclicChar_sub_mul q d.1 (t-d.2.1)
  have hR' := cyclicChar_sub_mul q d.1 (t-d.2.2)
  rw [hQ] at hQ'
  rw [hR] at hR'
  simp only [sectorOrbitValue,removeRepeatedAxes,residueTriple,chz,one_mul,mul_one,hQ,hR]
  linear_combination r.Q₁*hQ'+r.R₁*hR'
