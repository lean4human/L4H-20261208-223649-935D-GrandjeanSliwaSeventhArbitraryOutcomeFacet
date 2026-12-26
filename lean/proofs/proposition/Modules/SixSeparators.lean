import SettingModeBinding

open scoped BigOperators
open SliwaSeventhFacet

def SliwaSeventhFacet.evalMonomial {F : Type*} [CommRing F]
    (p : F × F × F) (e : ℕ × ℕ × ℕ) : F :=
  p.1^e.1*p.2.1^e.2.1*p.2.2^e.2.2

theorem SliwaSeventhFacet.evalMonomial_stepX {F : Type*} [CommRing F]
    (p : F × F × F) (e : ℕ × ℕ × ℕ) :
    evalMonomial p (stepX e) = p.1 * evalMonomial p e := by
  simp only [evalMonomial,stepX,pow_succ]
  ring

theorem SliwaSeventhFacet.evalMonomial_stepY {F : Type*} [CommRing F]
    (p : F × F × F) (e : ℕ × ℕ × ℕ) :
    evalMonomial p (stepY e) = p.2.1 * evalMonomial p e := by
  simp only [evalMonomial,stepY,pow_succ]
  ring

theorem SliwaSeventhFacet.evalMonomial_stepZ {F : Type*} [CommRing F]
    (p : F × F × F) (e : ℕ × ℕ × ℕ) :
    evalMonomial p (stepZ e) = p.2.2 * evalMonomial p e := by
  simp only [evalMonomial,stepZ,pow_succ]
  ring

def SliwaSeventhFacet.sixNodes {F : Type*} (a b c : F) : Fin 6 → F × F × F :=
  ![(b,a,a),(c,a,a),(b,a,b),(b,c,b),(c,c,a),(c,c,b)]

theorem SliwaSeventhFacet.sixNodes_separated {F : Type*} [Field F] (a b c : F)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (r : Fin 6 → F)
    (hs : ∀ e : ℕ × ℕ × ℕ, 1 ≤ chartSum e → chartSum e ≤ 4 →
      ∑ i, r i * evalMonomial (sixNodes a b c i) e = 0) :
    r=0 := by
  let p := sixNodes a b c
  have sepX (x y z : F) :
      ∑ i : Fin 6, r i * ((p i).1*((p i).1-x)*((p i).2.1-y)*((p i).2.2-z))=0 := by
    have h₁ := hs (2,1,1) (by decide) (by decide)
    have h₂ := hs (2,1,0) (by decide) (by decide)
    have h₃ := hs (2,0,1) (by decide) (by decide)
    have h₄ := hs (2,0,0) (by decide) (by decide)
    have h₅ := hs (1,1,1) (by decide) (by decide)
    have h₆ := hs (1,1,0) (by decide) (by decide)
    have h₇ := hs (1,0,1) (by decide) (by decide)
    have h₈ := hs (1,0,0) (by decide) (by decide)
    have he (i : Fin 6) :
        r i * ((p i).1*((p i).1-x)*((p i).2.1-y)*((p i).2.2-z)) =
        r i*evalMonomial (p i) (2,1,1)-z*(r i*evalMonomial (p i) (2,1,0))-
          y*(r i*evalMonomial (p i) (2,0,1))+y*z*(r i*evalMonomial (p i) (2,0,0))-
          x*(r i*evalMonomial (p i) (1,1,1))+x*z*(r i*evalMonomial (p i) (1,1,0))+
          x*y*(r i*evalMonomial (p i) (1,0,1))-x*y*z*(r i*evalMonomial (p i) (1,0,0)) := by
      simp only [evalMonomial,pow_zero,pow_one,mul_one]
      ring
    simp_rw [he]
    simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,p,
      h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,mul_zero,add_zero,sub_zero]
  have sepY (x y z : F) :
      ∑ i : Fin 6, r i * ((p i).2.1*((p i).2.1-y)*((p i).1-x)*((p i).2.2-z))=0 := by
    have h₁ := hs (1,2,1) (by decide) (by decide)
    have h₂ := hs (1,2,0) (by decide) (by decide)
    have h₃ := hs (0,2,1) (by decide) (by decide)
    have h₄ := hs (0,2,0) (by decide) (by decide)
    have h₅ := hs (1,1,1) (by decide) (by decide)
    have h₆ := hs (1,1,0) (by decide) (by decide)
    have h₇ := hs (0,1,1) (by decide) (by decide)
    have h₈ := hs (0,1,0) (by decide) (by decide)
    have he (i : Fin 6) :
        r i * ((p i).2.1*((p i).2.1-y)*((p i).1-x)*((p i).2.2-z)) =
        r i*evalMonomial (p i) (1,2,1)-z*(r i*evalMonomial (p i) (1,2,0))-
          x*(r i*evalMonomial (p i) (0,2,1))+x*z*(r i*evalMonomial (p i) (0,2,0))-
          y*(r i*evalMonomial (p i) (1,1,1))+y*z*(r i*evalMonomial (p i) (1,1,0))+
          y*x*(r i*evalMonomial (p i) (0,1,1))-y*x*z*(r i*evalMonomial (p i) (0,1,0)) := by
      simp only [evalMonomial,pow_zero,pow_one,mul_one,one_mul]
      ring
    simp_rw [he]
    simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,p,
      h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,mul_zero,add_zero,sub_zero]
  have sepZ (x y z : F) :
      ∑ i : Fin 6, r i * ((p i).2.2*((p i).2.2-z)*((p i).1-x)*((p i).2.1-y))=0 := by
    have h₁ := hs (1,1,2) (by decide) (by decide)
    have h₂ := hs (1,0,2) (by decide) (by decide)
    have h₃ := hs (0,1,2) (by decide) (by decide)
    have h₄ := hs (0,0,2) (by decide) (by decide)
    have h₅ := hs (1,1,1) (by decide) (by decide)
    have h₆ := hs (1,0,1) (by decide) (by decide)
    have h₇ := hs (0,1,1) (by decide) (by decide)
    have h₈ := hs (0,0,1) (by decide) (by decide)
    have he (i : Fin 6) :
        r i * ((p i).2.2*((p i).2.2-z)*((p i).1-x)*((p i).2.1-y)) =
        r i*evalMonomial (p i) (1,1,2)-y*(r i*evalMonomial (p i) (1,0,2))-
          x*(r i*evalMonomial (p i) (0,1,2))+x*y*(r i*evalMonomial (p i) (0,0,2))-
          z*(r i*evalMonomial (p i) (1,1,1))+z*y*(r i*evalMonomial (p i) (1,0,1))+
          z*x*(r i*evalMonomial (p i) (0,1,1))-z*x*y*(r i*evalMonomial (p i) (0,0,1)) := by
      simp only [evalMonomial,pow_zero,pow_one,mul_one,one_mul]
      ring
    simp_rw [he]
    simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,p,
      h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,mul_zero,add_zero,sub_zero]
  have H₀ := sepX c c b
  have H₁ := sepX b c b
  have H₂ := sepY c c a
  have H₃ := sepY c a a
  have H₄ := sepZ b a b
  have H₅ := sepZ b a a
  simp [Fin.sum_univ_succ,p,sixNodes] at H₀ H₁ H₂ H₃ H₄ H₅
  funext i
  fin_cases i <;>
    simp_all [sub_eq_zero,Ne.symm hab,Ne.symm hac,Ne.symm hbc]
