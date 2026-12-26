import TrivialSector

open scoped BigOperators
open SliwaSeventhFacet

theorem SliwaSeventhFacet.characterProjection_sum {K : ℕ} [NeZero K] {I : Type*} [Fintype I]
    (p : Shift K) (f : I → CyclicStrategy K → ℂ) (a : CyclicStrategy K) :
    characterProjection p (fun x => ∑ i, f i x) a = ∑ i, characterProjection p (f i) a := by
  unfold characterProjection
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]

theorem SliwaSeventhFacet.characterProjection_smul {K : ℕ} [NeZero K]
    (p : Shift K) (c : ℂ) (f : CyclicStrategy K → ℂ) (a : CyclicStrategy K) :
    characterProjection p (fun x => c*f x) a = c*characterProjection p f a := by
  unfold characterProjection
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem SliwaSeventhFacet.characterProjection_setting_sum {K : ℕ} [NeZero K]
    {I : Type*} [Fintype I] (p : Shift K) (r : I → ℂ) (m : I → Settings)
    (q : I → ZMod K × ZMod K × ZMod K) (a : CyclicStrategy K) :
    characterProjection p (fun v => ∑ i, r i * settingChar (m i) (q i) v) a =
      ∑ i, if frequencySector (m i) (q i)=p then r i*settingChar (m i) (q i) a else 0 := by
  classical
  rw [characterProjection_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [characterProjection_smul,characterProjection_settingChar,mul_ite,mul_zero]

theorem SliwaSeventhFacet.setting_sum_decomposes {K : ℕ} [NeZero K]
    {I : Type*} [Fintype I] (r : I → ℂ) (m : I → Settings)
    (q : I → ZMod K × ZMod K × ZMod K) (a : CyclicStrategy K) :
    (∑ p : Shift K, characterProjection p (fun v => ∑ i, r i*settingChar (m i) (q i) v) a) =
      ∑ i, r i*settingChar (m i) (q i) a := by
  classical
  simp only [characterProjection_setting_sum]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true]

/-- For any finite linear combination of actual setting monomials, every character
component of a vanishing evaluation vanishes on the same concrete saturators. -/
theorem SliwaSeventhFacet.setting_sum_sector_zero {K : ℕ} [NeZero K]
    {I : Type*} [Fintype I] (r : I → ℂ) (m : I → Settings)
    (q : I → ZMod K × ZMod K × ZMod K)
    (h : ∀ a : CyclicStrategy K, cyclicSaturates a → ∑ i, r i*settingChar (m i) (q i) a=0)
    (p : Shift K) (a : CyclicStrategy K) (ha : cyclicSaturates a) :
    (∑ i, if frequencySector (m i) (q i)=p then r i*settingChar (m i) (q i) a else 0)=0 := by
  classical
  rw [← characterProjection_setting_sum]
  exact characterProjection_zero_on_saturators p _ h a ha
