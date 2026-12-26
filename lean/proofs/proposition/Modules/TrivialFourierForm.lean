import OrbitCoordinates

open scoped BigOperators
open SliwaSeventhFacet

def SliwaSeventhFacet.signedSettingSum {K : ℕ} (m : Settings) (a : CyclicStrategy K) : ZMod K :=
  (if m.1=0 then a.1 m.1 else -a.1 m.1) +
  (if m.2.1=0 then a.2.1 m.2.1 else -a.2.1 m.2.1) +
  (if m.2.2=0 then a.2.2 m.2.2 else -a.2.2 m.2.2)

theorem SliwaSeventhFacet.settingChar_trivial_sector {K : ℕ} [NeZero K]
    (m : Settings) (p : ZMod K × ZMod K × ZMod K) (hp : frequencySector m p = 0)
    (a : CyclicStrategy K) :
    settingChar m p a =
      cyclicChar (if m.2.2=0 then p.2.2 else -p.2.2) (signedSettingSum m a) := by
  have h₁ : (if m.1=0 then p.1 else -p.1) = (if m.2.2=0 then p.2.2 else -p.2.2) :=
    sub_eq_zero.mp (congrArg Prod.fst hp)
  have h₂ : (if m.2.1=0 then p.2.1 else -p.2.1) = (if m.2.2=0 then p.2.2 else -p.2.2) :=
    sub_eq_zero.mp (congrArg Prod.snd hp)
  rw [← h₁] at h₂
  have hstep (x : Fin 2) (q y : ZMod K) :
      cyclicChar q y = cyclicChar (if x=0 then q else -q) (if x=0 then y else -y) := by
    by_cases h : x=0 <;> simp [h,cyclicChar]
  unfold settingChar signedSettingSum
  rw [hstep m.1 p.1 _, hstep m.2.1 p.2.1 _, hstep m.2.2 p.2.2 _,h₂,h₁]
  rw [cyclicChar_add,cyclicChar_add]

theorem SliwaSeventhFacet.characterProjection_trivial_term {K : ℕ} [NeZero K]
    (m : Settings) (p : ZMod K × ZMod K × ZMod K) (a : CyclicStrategy K) :
    characterProjection 0 (settingChar m p) a =
      if frequencySector m p=0 then
        cyclicChar (if m.2.2=0 then p.2.2 else -p.2.2) (signedSettingSum m a) else 0 := by
  classical
  rw [characterProjection_settingChar]
  split
  · exact settingChar_trivial_sector m p (by assumption) a
  · rfl

theorem SliwaSeventhFacet.diagonal_stratum_realized {K : ℕ} [NeZero K] (s : ℤ)
    (hs : 0 ≤ s ∧ s < K) (e : ℤ × ℤ × ℤ)
    (he₀ : 0 ≤ e.1 ∧ 0 ≤ e.2.1 ∧ 0 ≤ e.2.2) (he : tripleTotal e = s) :
    ∃ a : Saturator K, baseSum a.val = s ∧ otherSum a.val = s ∧
      partySums a.val = (s-e.1,s-e.2.1,s-e.2.2) := by
  let d : ℤ × ℤ × ℤ := (s-e.1,s-e.2.1,s-e.2.2)
  have hh (x y z : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (h : x+y+z = s) :
      0 ≤ s-x ∧ s-x < K := by omega
  have hs' : e.1+e.2.1+e.2.2 = s := he
  have hd : tripleTotal d = s+s := by change (s-e.1)+(s-e.2.1)+(s-e.2.2)=s+s; omega
  obtain ⟨a,ha,hb,hc⟩ := residue_orbit_realized s s d hs hs
    (hh e.1 e.2.1 e.2.2 he₀.1 he₀.2.1 he₀.2.2 hs')
    (hh e.2.1 e.1 e.2.2 he₀.2.1 he₀.1 he₀.2.2 (by omega))
    (hh e.2.2 e.1 e.2.1 he₀.2.2 he₀.1 he₀.2.1 (by omega)) (hd ▸ Int.ModEq.refl _)
  have ha' : saturationStratum (K : ℤ) (baseSum a) (otherSum a) (partySums a) := by
    rw [ha,hb,hc]
    by_cases h : s=0
    · right; right
      have hx : e.1=0 := by omega
      have hy : e.2.1=0 := by omega
      have hz : e.2.2=0 := by omega
      simp [h,d,hx,hy,hz]
    · left
      exact ⟨by omega,by omega,by simpa [inBox,d] using he₀,hd⟩
  exact ⟨⟨a,ha'⟩,ha,hb,hc⟩
