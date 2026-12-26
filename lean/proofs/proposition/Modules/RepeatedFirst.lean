import RepeatedPulses

open SliwaSeventhFacet

theorem SliwaSeventhFacet.pulses_on_middle_axes {K : ℕ} [NeZero K]
    (q : Triple (ZMod K)) (G : SectorSeq K)
    (hf : ∀ x ≠ 0, G.f x=0 ∧ G.g x=0) (hl : ∀ x, x.val≤K-2 → AxisZero G x)
    (t : ℕ) (h₁ : 2≤t) (h₂ : t≤K-2) (hk : t<K) :
    sectorOrbitValue q G 0 (t:ZMod K) (t,0,0)=G.f 0 ∧
      sectorOrbitValue q G 0 (t:ZMod K) (0,t,0)=G.f 0 := by
  have hpos := ZMod.val_natCast_of_lt hk
  have hneg := val_neg_nat_lt t (by omega) hk
  have ht : (t:ZMod K)≠0 := by
    intro he
    have hv := (val_zero_iff _).mpr he
    omega
  obtain ⟨hA₀,hB₀,hC₀,hP₀,hQ₀,_⟩ := hl 0 (by simp [ZMod.val_zero])
  obtain ⟨hA,hB,_,_,_,_⟩ := hl (-(t:ZMod K)) (by omega)
  obtain ⟨_,_,_,hP,hQ,hR⟩ := hl (t:ZMod K) (by omega)
  have ch0 (r : ZMod K) : cyclicChar r 0=1 := by simp [cyclicChar]
  constructor <;>
    simp [sectorOrbitValue,residueTriple,ch0,hA₀,hB₀,hC₀,hP₀,hQ₀,hA,hB,hP,hQ,hR,(hf _ ht).2]

private theorem repeated_axis_row {K : ℕ} [NeZero K]
    (q : Triple (ZMod K)) (F : SectorSeq K) (hz : VanishesOnSaturators q F)
    (t : ℕ) (ht : 0<t) (hk : t<K) :
    sectorOrbitValue q F 0 (t:ZMod K) (t,0,0)=0 ∧
      sectorOrbitValue q F 0 (t:ZMod K) (0,t,0)=0 := by
  constructor
  · simpa only [Int.cast_natCast,Int.cast_zero] using
      sectorOrbit_axis_zero q F hz t ht hk ((t:ℤ),0,0) (Or.inl rfl)
  · simpa only [Int.cast_natCast,Int.cast_zero] using
      sectorOrbit_axis_zero q F hz t ht hk (0,(t:ℤ),0) (Or.inr (Or.inl rfl))

theorem SliwaSeventhFacet.repeated_first_offset_zero {K : ℕ} [NeZero K] (hK : 5≤K)
    (q : ZMod K) (hq : q≠0) (F : SectorSeq K) (hz : VanishesOnSaturators (q,0,0) F) :
    ∀ s t d, d.1+d.2.1+d.2.2=s+t → sectorOrbitValue (q,0,0) F s t d=0 := by
  obtain ⟨b,c,H,hHJ,_,hdiag,haxis⟩ := repeated_pulses hK q hq F hz
  have he₁ (t : ℕ) (ht : 2≤t) (ht' : t≤K-2) : H.f 0=c*K*cyclicChar q (t:ZMod K) := by
    have hh := hHJ 0 (t:ZMod K) (t,0,0) (by simp)
    rw [repeatedJets_axis_one q F b c t (by omega) (by omega),
      (repeated_axis_row (q,0,0) F hz t (by omega) (by omega)).1,zero_add,
      (pulses_on_middle_axes (q,0,0) H hdiag haxis t ht ht' (by omega)).1] at hh
    exact hh
  have he₂ : H.f 0=b*K := by
    let n : ℕ := 2
    have hh := hHJ 0 (n:ZMod K) (0,(n:ZMod K),0) (by simp)
    have hj := repeatedJets_axis_two q F b c n (by decide) (by dsimp [n]; omega)
    have hs := (repeated_axis_row (q,0,0) F hz n (by decide) (by dsimp [n]; omega)).2
    have hm := (pulses_on_middle_axes (q,0,0) H hdiag haxis n (by decide) (by dsimp [n]; omega) (by dsimp [n]; omega)).2
    rw [hj,hs,zero_add,hm] at hh
    exact hh
  have h₂ := he₁ 2 (by decide) (by omega)
  have h₃ := he₁ 3 (by decide) (by omega)
  let y := cyclicChar q 1
  have hy₁ : y≠1 := by
    intro h
    apply hq
    apply ZMod.injective_stdAddChar
    have he : cyclicChar q 1=cyclicChar (0:ZMod K) 1 := by simpa [cyclicChar,y] using h
    simpa [cyclicChar] using he
  have hd : (K:ℂ)*y^2*(y-1)*c=0 := by
    simp only [cyclicChar_nat,← show y=cyclicChar q 1 from rfl] at h₂ h₃
    linear_combination h₂-h₃
  have hK' : (K:ℂ)≠0 := by exact_mod_cast NeZero.ne K
  have hc : c=0 := (mul_eq_zero.mp hd).resolve_left
    (mul_ne_zero (mul_ne_zero hK' (pow_ne_zero _ (cyclicChar_ne_zero _ _))) (sub_ne_zero.mpr hy₁))
  have h0 : H.f 0=0 := by simpa [hc] using h₂
  have hb : b=0 := (mul_eq_zero.mp (he₂.symm.trans h0)).resolve_right hK'
  have hHF : SectorSame (q,0,0) H F := by
    intro s t d htot
    simpa only [hb,hc,subRepeatedJets,sectorOrbitValue,zero_mul,mul_zero,sub_zero,add_zero] using hHJ s t d htot
  intro s t d hd
  rw [← hHF s t d hd]
  exact pulses_zero hK (q,0,0) H (hHF.vanishes hz) hdiag haxis s t d
