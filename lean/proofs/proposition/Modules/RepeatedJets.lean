import RepeatedRecurrence

open SliwaSeventhFacet

noncomputable def SliwaSeventhFacet.subRepeatedJets {K : ℕ} [NeZero K] (q : ZMod K)
    (F : SectorSeq K) (b c : ℂ) : SectorSeq K where
  f x := F.f x-b*x.val
  g x := F.g x-c*x.val
  A x := F.A x+c*x.val
  B x := F.B x+b*x.val
  C x := F.C x+b*x.val
  P x := F.P x+b*x.val
  Q x := F.Q x+c*x.val*cyclicChar q x
  R x := F.R x+c*x.val*cyclicChar q x

theorem SliwaSeventhFacet.repeatedJets_diagonal {K : ℕ} [NeZero K]
    (q : ZMod K) (F : SectorSeq K) (b c : ℂ) (e : Triple ℕ) (he : chartSum e<K) :
    let a := cyclicChar q 1
    let G := subRepeatedJets q F b c
    distinctChart a 1 1 (fun x => G.f x) (fun x => G.g x)
      (fun x => G.A x) (fun x => G.B x) (fun x => G.C x)
      (fun x => G.P x) (fun x => G.Q x) (fun x => G.R x) e =
    distinctChart a 1 1 (fun x => F.f x) (fun x => F.g x)
      (fun x => F.A x) (fun x => F.B x) (fun x => F.C x)
      (fun x => F.P x) (fun x => F.Q x) (fun x => F.R x) e := by
  rcases e with ⟨x,y,z⟩
  change x+y+z<K at he
  have h₁ := ZMod.val_natCast_of_lt (show x<K by omega)
  have h₂ := ZMod.val_natCast_of_lt (show y<K by omega)
  have h₃ := ZMod.val_natCast_of_lt (show z<K by omega)
  have h₀ := ZMod.val_natCast_of_lt he
  simp only [repeated_chart,subRepeatedJets,chartSum,h₀,h₁,h₂,h₃,cyclicChar_nat,pow_add]
  push_cast
  ring

theorem SliwaSeventhFacet.repeatedJets_axis_one {K : ℕ} [NeZero K] (q : ZMod K)
    (F : SectorSeq K) (b c : ℂ) (t : ℕ) (ht : 0<t) (hK : t<K) :
    sectorOrbitValue (q,0,0) (subRepeatedJets q F b c) 0 (t:ZMod K) (t,0,0) =
      sectorOrbitValue (q,0,0) F 0 (t:ZMod K) (t,0,0)+c*K*cyclicChar q (t:ZMod K) := by
  have hPos := ZMod.val_natCast_of_lt hK
  have hNeg := val_neg_nat_lt t ht hK
  have ch0 (r : ZMod K) : cyclicChar r 0=1 := by simp [cyclicChar]
  have chz (x : ZMod K) : cyclicChar 0 x=1 := by simp [cyclicChar]
  simp only [sectorOrbitValue,residueTriple,subRepeatedJets,zero_sub,sub_zero,sub_self,
    ch0,chz,one_mul,mul_one,ZMod.val_zero,Nat.cast_zero,mul_zero,sub_zero,add_zero,hPos,hNeg,
    Nat.cast_sub (Nat.le_of_lt hK)]
  ring

theorem SliwaSeventhFacet.repeatedJets_axis_two {K : ℕ} [NeZero K] (q : ZMod K)
    (F : SectorSeq K) (b c : ℂ) (t : ℕ) (ht : 0<t) (hK : t<K) :
    sectorOrbitValue (q,0,0) (subRepeatedJets q F b c) 0 (t:ZMod K) (0,t,0) =
      sectorOrbitValue (q,0,0) F 0 (t:ZMod K) (0,t,0)+b*K := by
  have hPos := ZMod.val_natCast_of_lt hK
  have hNeg := val_neg_nat_lt t ht hK
  have ch0 (r : ZMod K) : cyclicChar r 0=1 := by simp [cyclicChar]
  have chz (x : ZMod K) : cyclicChar 0 x=1 := by simp [cyclicChar]
  have hprod := cyclicChar_sub_mul q 0 (t:ZMod K)
  rw [zero_sub,ch0] at hprod
  simp only [sectorOrbitValue,residueTriple,subRepeatedJets,zero_sub,sub_zero,sub_self,
    ch0,chz,one_mul,mul_one,ZMod.val_zero,Nat.cast_zero,mul_zero,sub_zero,add_zero,hPos,hNeg,
    Nat.cast_sub (Nat.le_of_lt hK)]
  linear_combination c*(t:ℂ)*hprod
