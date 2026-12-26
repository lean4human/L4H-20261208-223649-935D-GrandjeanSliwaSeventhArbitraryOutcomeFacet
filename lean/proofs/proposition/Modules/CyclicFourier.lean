import StrictSlack
import Mathlib.Analysis.Fourier.ZMod

open scoped BigOperators
open SliwaSeventhFacet

noncomputable def SliwaSeventhFacet.cyclicChar {K : ℕ} [NeZero K] (p x : ZMod K) : ℂ :=
  ZMod.stdAddChar (p*x)

theorem SliwaSeventhFacet.cyclicChar_add {K : ℕ} [NeZero K] (p x y : ZMod K) :
    cyclicChar p (x+y) = cyclicChar p x * cyclicChar p y := by
  simp only [cyclicChar,mul_add,AddChar.map_add_eq_mul]

theorem SliwaSeventhFacet.cyclicChar_orthogonal {K : ℕ} [NeZero K] (p q : ZMod K) :
    (∑ x : ZMod K, cyclicChar p x * cyclicChar (-q) x) =
      if p=q then (K : ℂ) else 0 := by
  simp_rw [cyclicChar,← AddChar.map_add_eq_mul,← add_mul,← sub_eq_add_neg]
  by_cases h : p=q
  · subst q; simp
  · rw [ite_eq_right h]
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar K (sub_ne_zero.mpr h))

theorem SliwaSeventhFacet.cyclicChar_independent {K : ℕ} [NeZero K] :
    LinearIndependent ℂ (cyclicChar (K := K)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc q
  have hh := congrArg (fun f : ZMod K → ℂ => ∑ x, f x * cyclicChar (-q) x) hc
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,zero_mul,Finset.sum_const_zero,
    Finset.sum_mul,mul_assoc] at hh
  rw [Finset.sum_comm] at hh
  simp only [← Finset.mul_sum,cyclicChar_orthogonal,mul_ite,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true] at hh
  exact (mul_eq_zero.mp hh).resolve_right (NeZero.ne (K : ℂ))

theorem SliwaSeventhFacet.cyclicChar_span {K : ℕ} [NeZero K] :
    Submodule.span ℂ (Set.range (cyclicChar (K := K))) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_span_eq_card cyclicChar_independent,Module.finrank_pi_fintype]
  simp

/-- Positive coordinate frequencies in the two-variable basis are counted only once at zero. -/
noncomputable def SliwaSeventhFacet.cyclicSiteChar {K : ℕ} [NeZero K]
    (i : Option (Fin 2 × {p : ZMod K // p ≠ 0})) (x : Fin 2 → ZMod K) : ℂ :=
  match i with
  | none => 1
  | some (j,p) => cyclicChar p.val (x j)

private def siteFrequency {K : ℕ} [NeZero K]
    (i : Option (Fin 2 × {p : ZMod K // p ≠ 0})) : ZMod K × ZMod K :=
  match i with
  | none => (0,0)
  | some (j,p) => if j = 0 then (p.val,0) else (0,p.val)

private theorem siteFrequency_injective {K : ℕ} [NeZero K] :
    Function.Injective (siteFrequency (K := K)) := by
  intro i j hij
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some a =>
      have htwo : a.1=0 ∨ a.1=1 := by omega
      rcases htwo with ha | ha <;> simp [siteFrequency,ha,Ne.symm a.2.property] at hij
  | some a =>
    cases j with
    | none =>
      have htwo : a.1=0 ∨ a.1=1 := by omega
      rcases htwo with ha | ha <;> simp [siteFrequency,ha,a.2.property] at hij
    | some b =>
      have ha' : a.1=0 ∨ a.1=1 := by omega
      have hb' : b.1=0 ∨ b.1=1 := by omega
      rcases ha' with ha | ha <;> rcases hb' with hb | hb <;>
        simp [siteFrequency,ha,hb,a.2.property,Ne.symm b.2.property] at hij
      all_goals
        exact congrArg some (Prod.ext (ha.trans hb.symm) (Subtype.ext hij))

private theorem cyclicPair_independent {K : ℕ} [NeZero K] :
    LinearIndependent ℂ (fun pq : ZMod K × ZMod K => fun xy : ZMod K × ZMod K =>
      cyclicChar pq.1 xy.1 * cyclicChar pq.2 xy.2) := by
  classical
  have hi := cyclicChar_independent (K := K)
  rw [Fintype.linearIndependent_iff] at hi ⊢
  intro c h
  have he (y : ZMod K) : ∑ i, (∑ j, c (i,j) * cyclicChar j y) • cyclicChar i = 0 := by
    funext x
    have hh := congrFun h (x,y)
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hh ⊢
    rw [Fintype.sum_prod_type] at hh
    simpa only [Finset.sum_mul,← mul_assoc,mul_right_comm] using hh
  rintro ⟨i,j⟩
  have hz : ∑ l, c (i,l) • cyclicChar l = 0 := by
    funext y
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using hi _ (he y) i
  exact hi _ hz j

theorem SliwaSeventhFacet.cyclicSiteChar_independent {K : ℕ} [NeZero K] :
    LinearIndependent ℂ (cyclicSiteChar (K := K)) := by
  let e : (Fin 2 → ZMod K) ≃ (ZMod K × ZMod K) := finTwoArrowEquiv _
  let L : (ZMod K × ZMod K → ℂ) →ₗ[ℂ] ((Fin 2 → ZMod K) → ℂ) := {
    toFun f x := f (e x)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  have hi : Function.Injective L := fun f g h => funext (fun z => by
    obtain ⟨x,rfl⟩ := e.surjective z
    exact congrFun h x)
  have h := (cyclicPair_independent.comp siteFrequency siteFrequency_injective).map' L
    (LinearMap.ker_eq_bot.mpr hi)
  convert h using 1
  funext i x
  rcases i with _ | ⟨j,p⟩
  · simp [cyclicSiteChar,siteFrequency,L,cyclicChar]
  · have hj : j=0 ∨ j=1 := by omega
    rcases hj with rfl | rfl <;>
      simp [cyclicSiteChar,siteFrequency,L,e,finTwoArrowEquiv,cyclicChar]
