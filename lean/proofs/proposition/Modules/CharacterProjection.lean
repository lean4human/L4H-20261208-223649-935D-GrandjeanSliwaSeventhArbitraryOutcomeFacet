import CyclicShift

open scoped BigOperators
open SliwaSeventhFacet

noncomputable def SliwaSeventhFacet.shiftCharacter {K : ℕ} [NeZero K]
    (p h : Shift K) : ℂ :=
  cyclicChar p.1 h.1 * cyclicChar p.2 h.2

theorem SliwaSeventhFacet.shiftCharacter_sum {K : ℕ} [NeZero K] (p q : Shift K) :
    (∑ h : Shift K, shiftCharacter p h * shiftCharacter (-q) h) =
      if p=q then (K : ℂ)^2 else 0 := by
  classical
  rw [Fintype.sum_prod_type]
  simp only [shiftCharacter,Prod.fst_neg,Prod.snd_neg]
  have he (h₁ h₂ : ZMod K) :
      cyclicChar p.1 h₁ * cyclicChar p.2 h₂ * (cyclicChar (-q.1) h₁ * cyclicChar (-q.2) h₂) =
        (cyclicChar p.1 h₁ * cyclicChar (-q.1) h₁)*(cyclicChar p.2 h₂ * cyclicChar (-q.2) h₂) := by
    ring
  simp_rw [he,← Finset.mul_sum,← Finset.sum_mul,cyclicChar_orthogonal,Prod.ext_iff]
  split <;> split <;> simp_all [pow_two]

noncomputable def SliwaSeventhFacet.characterProjection {K : ℕ} [NeZero K]
    (p : Shift K) (f : CyclicStrategy K → ℂ) (a : CyclicStrategy K) : ℂ :=
  ((K : ℂ)^2)⁻¹ * ∑ h : Shift K, shiftCharacter (-p) h * f (shiftCyclic h a)

theorem SliwaSeventhFacet.characterProjection_scalar {K : ℕ} [NeZero K]
    (p q : Shift K) (f : CyclicStrategy K → ℂ)
    (hf : ∀ h a, f (shiftCyclic h a) = shiftCharacter q h * f a)
    (a : CyclicStrategy K) :
    characterProjection p f a = if q=p then f a else 0 := by
  classical
  unfold characterProjection
  simp_rw [hf,← mul_assoc,← Finset.sum_mul,mul_comm (shiftCharacter (-p) _),shiftCharacter_sum]
  by_cases h : q=p
  · rw [ite_eq_left h,ite_eq_left h,← mul_assoc,inv_mul_cancel₀,one_mul]
    exact pow_ne_zero _ (NeZero.ne (K : ℂ))
  · simp [h]

def SliwaSeventhFacet.cyclicSaturates {K : ℕ} [NeZero K] (a : CyclicStrategy K) : Prop :=
  saturationStratum (K : ℤ) (baseSum (fromCyclic a)) (otherSum (fromCyclic a))
    (partySums (fromCyclic a))

theorem SliwaSeventhFacet.characterProjection_zero_on_saturators {K : ℕ} [NeZero K]
    (p : Shift K) (f : CyclicStrategy K → ℂ) (hf : ∀ a, cyclicSaturates a → f a = 0)
    (a : CyclicStrategy K) (ha : cyclicSaturates a) : characterProjection p f a = 0 := by
  have h (u : Shift K) : cyclicSaturates (shiftCyclic u a) := by
    have hh := shift_preserves_saturation u (fromCyclic a)
    simpa only [cyclicSaturates,toCyclic_fromCyclic] using hh.mpr ha
  unfold characterProjection
  simp only [fun u => hf (shiftCyclic u a) (h u),mul_zero,Finset.sum_const_zero]

private def signedFrequency {K : ℕ} (x : Fin 2) (p : ZMod K) : ZMod K :=
  if x = 0 then p else -p

private theorem cyclicChar_step {K : ℕ} [NeZero K] (x : Fin 2) (p h : ZMod K) :
    cyclicChar p (if x = 0 then h else -h) = cyclicChar (signedFrequency x p) h := by
  by_cases hx : x=0 <;> simp [signedFrequency,hx,cyclicChar]

/-- The sector label of a full-setting Fourier monomial consists of the two
differences of its signed frequencies with the third site's frequency. -/
def SliwaSeventhFacet.frequencySector {K : ℕ} (m : Settings) (p : ZMod K × ZMod K × ZMod K) :
    Shift K :=
  (signedFrequency m.1 p.1-signedFrequency m.2.2 p.2.2,
   signedFrequency m.2.1 p.2.1-signedFrequency m.2.2 p.2.2)

noncomputable def SliwaSeventhFacet.settingChar {K : ℕ} [NeZero K] (m : Settings)
    (p : ZMod K × ZMod K × ZMod K) (a : CyclicStrategy K) : ℂ :=
  cyclicChar p.1 (a.1 m.1) * cyclicChar p.2.1 (a.2.1 m.2.1) * cyclicChar p.2.2 (a.2.2 m.2.2)

theorem SliwaSeventhFacet.settingChar_shift {K : ℕ} [NeZero K] (m : Settings)
    (p : ZMod K × ZMod K × ZMod K) (h : Shift K) (a : CyclicStrategy K) :
    settingChar m p (shiftCyclic h a) = shiftCharacter (frequencySector m p) h * settingChar m p a := by
  have he (s t u : ZMod K) :
      cyclicChar s h.1*cyclicChar t h.2*cyclicChar u (-h.1-h.2) =
        cyclicChar (s-u) h.1*cyclicChar (t-u) h.2 := by
    simp only [cyclicChar,← AddChar.map_add_eq_mul]
    congr 1
    ring
  unfold settingChar shiftCharacter frequencySector
  rw [shift_phase]
  simp only [cyclicChar_step,he]

theorem SliwaSeventhFacet.characterProjection_settingChar {K : ℕ} [NeZero K]
    (p : Shift K) (m : Settings) (q : ZMod K × ZMod K × ZMod K) (a : CyclicStrategy K) :
    characterProjection p (settingChar m q) a =
      if frequencySector m q=p then settingChar m q a else 0 :=
  characterProjection_scalar p (frequencySector m q) _ (settingChar_shift m q) a
