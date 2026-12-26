import RepeatedAxisTransfer

open SliwaSeventhFacet

private theorem repeated_nodes_zero (y m n o p : ℂ) (hy : y≠1)
    (h₀ : m+n+o+p=0) (h₁ : m+n*y+o+p*y=0)
    (h₂ : m+n+o*y+p*y=0) (h₃ : m+n*y+o*y+p*y^2=0) :
    m=0 ∧ n=0 ∧ o=0 ∧ p=0 := by
  have hh : (y-1)^2*p=0 := by linear_combination h₃-h₁-h₂+h₀
  have hp := (mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr hy))
  have hhn : (y-1)*n=0 := by linear_combination h₁-h₀-(y-1)*hp
  have hho : (y-1)*o=0 := by linear_combination h₂-h₀-(y-1)*hp
  have hn := (mul_eq_zero.mp hhn).resolve_left (sub_ne_zero.mpr hy)
  have ho := (mul_eq_zero.mp hho).resolve_left (sub_ne_zero.mpr hy)
  exact ⟨by simpa [hn,ho,hp] using h₀,hn,ho,hp⟩

theorem SliwaSeventhFacet.repeated_pulses {K : ℕ} [NeZero K] (hK : 5≤K)
    (q : ZMod K) (hq : q≠0) (F : SectorSeq K) (hz : VanishesOnSaturators (q,0,0) F) :
    ∃ b c : ℂ, ∃ H : SectorSeq K,
      SectorSame (q,0,0) H (subRepeatedJets q F b c) ∧
      ZeroOnDiagonal (q,0,0) H ∧
      (∀ x ≠ 0, H.f x=0 ∧ H.g x=0) ∧ (∀ x, x.val≤K-2 → AxisZero H x) := by
  obtain ⟨b,c,G,hG,hGz,hd⟩ := repeated_normal_diagonal q hq F hz
  obtain ⟨r,hr⟩ := repeated_axis_coeffs hK q hq G hGz hd
  let H := removeRepeatedAxes q G r
  have hlo : ∀ x, x.val≤K-2 → AxisZero H x := by
    intro x hx
    rcases hr x hx with ⟨hA,hP,hB,hC,hQ,hR⟩
    exact ⟨sub_eq_zero.mpr hA,sub_eq_zero.mpr hB,sub_eq_zero.mpr hC,
      sub_eq_zero.mpr hP,sub_eq_zero.mpr hQ,sub_eq_zero.mpr hR⟩
  have hHd : ∀ x ≠ 0, H.f x=0 ∧ H.g x=0 := hd
  let y := cyclicChar q 1
  have chz (x : ZMod K) : cyclicChar 0 x=1 := by simp [cyclicChar]
  have hy : y≠1 := by
    intro h
    apply hq
    apply ZMod.injective_stdAddChar
    have he : cyclicChar q 1=cyclicChar (0:ZMod K) 1 := by rw [chz]; exact h
    simpa [cyclicChar] using he
  let m := r.P+r.B₀+r.C₀
  let n := r.B₁+r.R₀
  let o := r.C₁+r.Q₀
  let p := r.A+r.Q₁+r.R₁
  have hm (j k : ℕ) (hj : j≤1) (hk : k≤1) : m+n*y^j+o*y^k+p*y^(j+k)=0 := by
    let s : ZMod K := (1+j+k:ℕ)
    let d : Triple (ZMod K) := (s-1,s-j,s-k)
    have ht : d.1+d.2.1+d.2.2=s+s := by
      simp only [s,d,Nat.cast_add,Nat.cast_one]
      ring
    have hx := removeRepeatedAxes_value q G r s s d ht
    have hEq : d.1=(↑(j+k):ZMod K) := by simp only [d,s,Nat.cast_add,Nat.cast_one]; ring
    change sectorOrbitValue (q,0,0) G s s d - sectorOrbitValue (q,0,0) H s s d = _ at hx
    rw [show s-d.2.1=(j:ZMod K) by simp [d],
      show s-d.2.2=(k:ZMod K) by simp [d],hEq,cyclicChar_nat,cyclicChar_nat,cyclicChar_nat] at hx
    have hv : sectorOrbitValue (q,0,0) G s s d=0 := by
      have hh := sectorOrbit_on_diagonal (q,0,0) G (1,j,k)
      dsimp only [chartSum] at hh
      simp only [Nat.cast_one] at hh
      rw [hh]
      exact hGz (1,j,k) (by change 1+j+k<K; omega)
    have hHv : sectorOrbitValue (q,0,0) H s s d=0 := by
      have hne : s≠0 := by
        intro he
        have hv := (val_zero_iff _).mpr he
        change (((1+j+k:ℕ):ZMod K)).val=0 at hv
        rw [ZMod.val_natCast_of_lt (by omega)] at hv
        omega
      have hlow (i : ℕ) (hi : i≤1) := hlo (i:ZMod K) (by
        rw [ZMod.val_natCast_of_lt (by omega)]; omega)
      have h₀ := hHd s hne
      have h₁ := hlow 1 le_rfl
      have h₂ := hlow j hj
      have h₃ := hlow k hk
      simp only [sectorOrbitValue,residueTriple,d,sub_sub_cancel,Nat.cast_one] at h₁ ⊢
      simp only [h₀.1,h₀.2,h₁.1,h₂.2.1,h₃.2.2.1,h₁.2.2.2.1,h₂.2.2.2.2.1,h₃.2.2.2.2.2,
        mul_zero,add_zero]
    rw [hv,hHv,sub_self] at hx
    exact hx.symm
  have h₀ : m+n+o+p=0 := by simpa using hm 0 0 (by decide) (by decide)
  have h₁ : m+n*y+o+p*y=0 := by simpa using hm 1 0 (by decide) (by decide)
  have h₂ : m+n+o*y+p*y=0 := by simpa using hm 0 1 (by decide) (by decide)
  have h₃ : m+n*y+o*y+p*y^2=0 := by simpa using hm 1 1 (by decide) (by decide)
  obtain ⟨hm₀,hn₀,ho₀,hp₀⟩ := repeated_nodes_zero y m n o p hy h₀ h₁ h₂ h₃
  have hHG : SectorSame (q,0,0) H G := by
    intro s t d htot
    have hh := removeRepeatedAxes_value q G r s t d htot
    change sectorOrbitValue (q,0,0) G s t d-sectorOrbitValue (q,0,0) H s t d =
      m+n*cyclicChar q (s-d.2.1)+o*cyclicChar q (s-d.2.2)+p*cyclicChar q d.1 at hh
    rw [hm₀,hn₀,ho₀,hp₀] at hh
    simp only [zero_mul,add_zero] at hh
    exact (sub_eq_zero.mp hh).symm
  exact ⟨b,c,H,fun s t d htot => (hHG s t d htot).trans (hG s t d htot),
    chartZero_of_same hHG hGz,hHd,hlo⟩
