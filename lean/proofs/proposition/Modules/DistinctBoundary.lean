import DistinctPulses

open scoped BigOperators
open SliwaSeventhFacet

theorem SliwaSeventhFacet.sectorOrbit_axis_zero {K : ℕ} [NeZero K]
    (q : Triple (ZMod K)) (F : SectorSeq K) (hz : VanishesOnSaturators q F)
    (t : ℕ) (ht : 0<t) (hk : t<K) (d : Triple ℤ) (hd : onAxis (t:ℤ) d) :
    sectorOrbitValue q F 0 (t:ZMod K) (d.1,d.2.1,d.2.2)=0 := by
  obtain ⟨a,h₁,h₂,h₃⟩ := axis_stratum_realized (K:=K) (t:ℤ) (by exact_mod_cast And.intro ht hk) d hd
  have hbase : cyclicBase (toCyclic a.val)=0 := by
    have h := congrArg (fun z : ℤ => (z : ZMod K)) h₁
    simpa only [baseSum_as_cyclic,Int.cast_natCast,ZMod.natCast_zmod_val,Int.cast_zero] using h
  have hother : cyclicOther (toCyclic a.val)=(t:ZMod K) := by
    have h := congrArg (fun z : ℤ => (z : ZMod K)) h₂
    simpa only [otherSum_as_cyclic,Int.cast_natCast,ZMod.natCast_zmod_val] using h
  have hparties : cyclicParties (toCyclic a.val)=((d.1 : ZMod K),(d.2.1 : ZMod K),(d.2.2 : ZMod K)) := by
    rw [partySums_as_cyclic] at h₃
    exact Prod.ext
      (by simpa only [Int.cast_natCast,ZMod.natCast_zmod_val] using
        congrArg (fun z : Triple ℤ => (z.1 : ZMod K)) h₃)
      (Prod.ext
        (by simpa only [Int.cast_natCast,ZMod.natCast_zmod_val] using
          congrArg (fun z : Triple ℤ => (z.2.1 : ZMod K)) h₃)
        (by simpa only [Int.cast_natCast,ZMod.natCast_zmod_val] using
          congrArg (fun z : Triple ℤ => (z.2.2 : ZMod K)) h₃))
  simpa only [hbase,hother,hparties] using hz a

theorem SliwaSeventhFacet.val_neg_nat_lt {K : ℕ} [NeZero K]
    (n : ℕ) (hn : 0<n) (hk : n<K) : (-(n:ZMod K)).val=K-n := by
  have h := ZMod.val_intCast (n:=K) (-(n:ℤ))
  rw [Int.cast_neg,Int.cast_natCast] at h
  rw [residue_neg _ _ (by omega) ⟨by omega,by omega⟩] at h
  simp only [ite_eq_right (show (n:ℤ)≠0 by omega)] at h
  omega

theorem SliwaSeventhFacet.pulses_diagonal {K : ℕ} [NeZero K] (hK : 5≤K)
    (q : Triple (ZMod K)) (G : SectorSeq K) (hz : VanishesOnSaturators q G)
    (hf : ∀ x ≠ 0, G.f x=0 ∧ G.g x=0) (hl : ∀ x, x.val ≤ K-2 → AxisZero G x) :
    G.f 0+G.g 0=0 ∧ G.A (-1)+G.P (-1)=0 ∧ G.B (-1)+G.Q (-1)=0 ∧
      G.C (-1)+G.R (-1)=0 := by
  let n := K-1
  have hn : n<K := by dsimp [n]; omega
  have he : (n:ZMod K)=-1 := by
    change ((K-1:ℕ):ZMod K)=-1
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one, zero_sub]
  have hne : (n:ZMod K)≠0 := by
    intro h
    have hv := (val_zero_iff _).mpr h
    rw [ZMod.val_natCast_of_lt hn] at hv
    dsimp [n] at hv
    omega
  have hbase := hl 0 (by simp [ZMod.val_zero])
  have h₀ := sectorOrbit_diagonal_zero q G hz (0,0,0) (by change 0<K; omega)
  have h₁ := sectorOrbit_diagonal_zero q G hz (n,0,0) (by simpa [chartSum] using hn)
  have h₂ := sectorOrbit_diagonal_zero q G hz (0,n,0) (by simpa [chartSum] using hn)
  have h₃ := sectorOrbit_diagonal_zero q G hz (0,0,n) (by simpa [chartSum] using hn)
  have hd : G.f (-1)=0 ∧ G.g (-1)=0 := he ▸ hf _ hne
  rcases hbase with ⟨hA,hB,hC,hP,hQ,hR⟩
  simp [distinctChart,chartSum,hA,hB,hC,hP,hQ,hR] at h₀
  simp [distinctChart,chartSum,hA,hB,hC,hP,hQ,hR,hd.1,hd.2,he] at h₁ h₂ h₃
  exact ⟨h₀,h₁,h₂,h₃⟩

theorem SliwaSeventhFacet.pulses_boundary {K : ℕ} [NeZero K] (hK : 5≤K)
    (q : Triple (ZMod K)) (G : SectorSeq K) (hz : VanishesOnSaturators q G)
    (hf : ∀ x ≠ 0, G.f x=0 ∧ G.g x=0) (hl : ∀ x, x.val ≤ K-2 → AxisZero G x) :
    G.f 0=0 ∧ G.A (-1)=0 ∧ G.B (-1)=0 ∧ G.C (-1)=0 := by
  have hk1 : 1<K := by omega
  have hk2 : 2<K := by omega
  have hval₁ : (1:ZMod K).val=1 := by
    simpa only [Nat.cast_one] using ZMod.val_natCast_of_lt hk1
  have hval₂ : (2:ZMod K).val=2 := by
    simpa only [Nat.cast_ofNat] using ZMod.val_natCast_of_lt hk2
  have hvalNegTwo : (-2:ZMod K).val=K-2 := by
    simpa only [Nat.cast_ofNat] using val_neg_nat_lt 2 (by decide) hk2
  have hn₁ : (1:ZMod K)≠0 := by
    intro h
    have hv := (val_zero_iff _).mpr h
    omega
  have hn₂ : (2:ZMod K)≠0 := by
    intro h
    have hv := (val_zero_iff _).mpr h
    omega
  obtain ⟨hA₀,hB₀,hC₀,hP₀,hQ₀,hR₀⟩ := hl 0 (by simp [ZMod.val_zero])
  obtain ⟨_,_,_,hP₁,hQ₁,hR₁⟩ := hl 1 (by omega)
  obtain ⟨_,_,_,_,hQ₂,hR₂⟩ := hl 2 (by omega)
  have hA₂ := (hl (-2) (by omega)).1
  have h₂ := sectorOrbit_axis_zero q G hz 2 (by decide) hk2 (2,0,0) (Or.inl rfl)
  have h₁a := sectorOrbit_axis_zero q G hz 1 (by decide) hk1 (1,0,0) (Or.inl rfl)
  have h₁b := sectorOrbit_axis_zero q G hz 1 (by decide) hk1 (0,1,0) (Or.inr (Or.inl rfl))
  have h₁c := sectorOrbit_axis_zero q G hz 1 (by decide) hk1 (0,0,1) (Or.inr (Or.inr rfl))
  have ch0 (r : ZMod K) : cyclicChar r 0=1 := by simp [cyclicChar]
  simp only [sectorOrbitValue,residueTriple,Int.cast_zero,Int.cast_ofNat,
    Nat.cast_ofNat,sub_zero,zero_sub,sub_self,ch0,one_mul,mul_one,
    hA₂,hB₀,hC₀,hP₀,hQ₂,hR₂,(hf _ hn₂).2,mul_zero,add_zero] at h₂
  have hf₀ : G.f 0=0 := h₂
  simp only [sectorOrbitValue,residueTriple,Int.cast_zero,Int.cast_one,Nat.cast_one,
    sub_zero,zero_sub,sub_self,ch0,one_mul,mul_one,hA₀,hB₀,hC₀,hP₀,hQ₀,hR₀,
    hP₁,hQ₁,hR₁,(hf _ hn₁).2,hf₀,mul_zero,zero_add,add_zero] at h₁a h₁b h₁c
  exact ⟨hf₀,
    (mul_eq_zero.mp h₁a).resolve_left (cyclicChar_ne_zero _ _),
    (mul_eq_zero.mp h₁b).resolve_left (cyclicChar_ne_zero _ _),
    (mul_eq_zero.mp h₁c).resolve_left (cyclicChar_ne_zero _ _)⟩
