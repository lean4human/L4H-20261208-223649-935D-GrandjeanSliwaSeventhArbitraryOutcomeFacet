import AxisNormalForm

open scoped BigOperators
open SliwaSeventhFacet

theorem SliwaSeventhFacet.sixNodes_separated_box {F : Type*} [Field F] (a b c : F)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (r : Fin 6 → F)
    (hs : ∀ e : ℕ × ℕ × ℕ, 1 ≤ chartSum e → chartSum e ≤ 4 →
      e.1 ≤ 2 → e.2.1 ≤ 2 → e.2.2 ≤ 2 →
      ∑ i, r i * evalMonomial (sixNodes a b c i) e = 0) :
    r=0 := by
  let p := sixNodes a b c
  have sepX (x y z : F) :
      ∑ i : Fin 6, r i * ((p i).1*((p i).1-x)*((p i).2.1-y)*((p i).2.2-z))=0 := by
    have h₁ := hs (2,1,1) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h₂ := hs (2,1,0) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h₃ := hs (2,0,1) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h₄ := hs (2,0,0) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h₅ := hs (1,1,1) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h₆ := hs (1,1,0) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h₇ := hs (1,0,1) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h₈ := hs (1,0,0) (by decide) (by decide) (by decide) (by decide) (by decide)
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
    have h₁ := hs (1,2,1) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h₂ := hs (1,2,0) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h₃ := hs (0,2,1) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h₄ := hs (0,2,0) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h₅ := hs (1,1,1) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h₆ := hs (1,1,0) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h₇ := hs (0,1,1) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h₈ := hs (0,1,0) (by decide) (by decide) (by decide) (by decide) (by decide)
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
    have h₁ := hs (1,1,2) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h₂ := hs (1,0,2) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h₃ := hs (0,1,2) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h₄ := hs (0,0,2) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h₅ := hs (1,1,1) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h₆ := hs (1,0,1) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h₇ := hs (0,1,1) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h₈ := hs (0,0,1) (by decide) (by decide) (by decide) (by decide) (by decide)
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

private theorem character_root_injective {K : ℕ} [NeZero K] :
    Function.Injective (fun q : ZMod K => cyclicChar q 1) := by
  intro a b h
  apply ZMod.injective_stdAddChar
  simpa [cyclicChar] using h

theorem SliwaSeventhFacet.sector_distinct_diagonal_normalForm_five {K : ℕ} [NeZero K] (hK : 5 ≤ K)
    (q : Triple (ZMod K)) (h₁ : q.1 ≠ q.2.1) (h₂ : q.1 ≠ q.2.2) (h₃ : q.2.1 ≠ q.2.2)
    (F : SectorSeq K)
    (hz : ∀ a : Saturator K, sectorOrbitValue q F (cyclicBase (toCyclic a.val))
      (cyclicOther (toCyclic a.val)) (cyclicParties (toCyclic a.val))=0) :
    ∃ G : SectorSeq K,
      (∀ s t d, sectorOrbitValue q G s t d = sectorOrbitValue q F s t d) ∧
      (∀ x ≠ 0, G.f x=0 ∧ G.g x=0) := by
  let a := cyclicChar q.1 1
  let b := cyclicChar q.2.1 1
  let c := cyclicChar q.2.2 1
  obtain ⟨α,β,h⟩ := distinctChart_diagonal_exponentials a b c
    (cyclicChar_ne_zero _ _) (cyclicChar_ne_zero _ _) (cyclicChar_ne_zero _ _)
    (fun he => h₁ (character_root_injective he))
    (fun he => h₂ (character_root_injective he))
    (fun he => h₃ (character_root_injective he))
    (fun x => F.f x) (fun x => F.g x) (fun x => F.A x) (fun x => F.B x) (fun x => F.C x)
    (fun x => F.P x) (fun x => F.Q x) (fun x => F.R x) (K-1)
    (fun e he => sectorOrbit_diagonal_zero q F hz e (by omega))
  refine ⟨moveDiagonalModes q F α β,moveDiagonalModes_value q F α β,?_⟩
  intro x hx
  have hlt := ZMod.val_lt x
  have hpos : 1 ≤ x.val := by
    by_contra! he
    have hzero : x.val=0 := by omega
    exact hx (by rw [← ZMod.natCast_zmod_val x,hzero,Nat.cast_zero])
  have hnat := h x.val hpos (by omega)
  have hr (r : ZMod K) : cyclicChar (-r) 1 = (cyclicChar r 1)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    simp only [cyclicChar,← AddChar.map_add_eq_mul]
    simp
  have hxpow (r : ZMod K) : cyclicChar r x = (cyclicChar r 1)^x.val := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    exact cyclicChar_nat r x.val
  rcases hnat with ⟨hf,hg⟩
  simp only [Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    ZMod.natCast_zmod_val] at hf hg
  simp only [moveDiagonalModes,frequencyExp,hxpow,hr]
  rw [hf,hg]
  simp [a,b,c,Matrix.vecHead,Matrix.vecTail]
