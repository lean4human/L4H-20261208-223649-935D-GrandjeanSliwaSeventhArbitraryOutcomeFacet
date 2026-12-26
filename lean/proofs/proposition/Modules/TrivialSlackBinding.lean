import TrivialOrbitBinding

open SliwaSeventhFacet

theorem SliwaSeventhFacet.trivialSlack_is_BellSlack {K : ℕ}
    (hK : 2 ≤ K) (a : Strategy K) :
    trivialSlack (F := ℝ) K (baseSum a).toNat (otherSum a).toNat
      (mixedResidues (K := K) (baseSum a) (partySums a))
      (mixedResidues (K := K) (otherSum a) (partySums a)) =
      bellValue (vertex a)-6*((K:ℝ)-1) := by
  let s := baseSum a
  let t := otherSum a
  let d := partySums a
  let m := (K : ℤ)
  have hm : 0 < m := by dsimp [m]; omega
  obtain ⟨hs,ht,h₁,h₂,h₃⟩ := residue_range (by omega : 0<K) a
  have hb := bellValue_vertex_slack hK a
  have hs' : (s.toNat : ℤ)=s := Int.toNat_of_nonneg hs.1
  have ht' : (t.toNat : ℤ)=t := Int.toNat_of_nonneg ht.1
  have hzero (q : ℤ) (hq : 0 ≤ q) : q.toNat = 0 ↔ q=0 := by omega
  have hd' (q : ℤ) : (((q%(K:ℤ)).toNat:ℕ):ℝ) = ((q%m:ℤ):ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (Int.emod_nonneg q hm.ne')
  have hcast (q : ℤ) (hq : 0 ≤ q) : (q.toNat : ℝ)=(q:ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hq
  change trivialSlack K s.toNat t.toNat (mixedResidues (K := K) s d)
    (mixedResidues (K := K) t d) = _
  unfold trivialSlack mixedResidues
  simp only [hd',hcast s hs.1,hcast t ht.1,hzero s hs.1,hzero t ht.1]
  have hmix₀ := residue_mixed_value m s d hs h₁ h₂ h₃
  have hmix₁ := residue_mixed_value m t d ht h₁ h₂ h₃
  have he : tripleTotal d = s+t+m*winding a := partySums_total a
  have hinteger : (s-d.1)%m+(s-d.2.1)%m+(s-d.2.2)%m+
      ((t-d.1)%m+(t-d.2.1)%m+(t-d.2.2)%m)-s-t+
        m*((if t=0 then 1 else 0)-(if s=0 then 1 else 0)) =
      m*integralSlack s t (winding a) d := by
    rw [hmix₀,hmix₁,he]
    unfold integralSlack
    ring
  have hc (P : Prop) [Decidable P] :
      ((if P then (1:ℤ) else 0):ℝ) = if P then 1 else 0 := by split <;> simp
  have hh := congrArg (fun x : ℤ => (x:ℝ)) hinteger
  push_cast at hh hb
  exact (by simpa only [hc,add_assoc,m,Int.cast_natCast] using hh : _ = (m:ℝ)* (integralSlack s t (winding a) d : ℝ)).trans hb.symm

theorem SliwaSeventhFacet.trivialOrbitKernel_real_Bell {K : ℕ} [NeZero K]
    (hK : 5 ≤ K) (f g H₁ H₂ H₃ L₁ L₂ L₃ : ℕ → ℝ)
    (hzero : ∀ a : Saturator K, signedOrbitValue f g H₁ H₂ H₃ L₁ L₂ L₃ a.val = 0) :
    ∃ c : ℝ, ∀ a : Strategy K,
      signedOrbitValue f g H₁ H₂ H₃ L₁ L₂ L₃ a =
        c*(bellValue (vertex a)-6*((K:ℝ)-1)) := by
  obtain ⟨c,hc⟩ := trivialOrbitKernel hK f g H₁ H₂ H₃ L₁ L₂ L₃ hzero
  exact ⟨c,fun a => (hc a).trans (congrArg (c * ·) (trivialSlack_is_BellSlack (by omega) a))⟩
