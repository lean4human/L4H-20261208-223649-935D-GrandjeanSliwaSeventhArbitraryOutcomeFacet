import EvaluationRank

open scoped BigOperators
open SliwaSeventhFacet

abbrev SliwaSeventhFacet.Site (K : ℕ) := Fin 2 → Fin K
abbrev SliwaSeventhFacet.SiteIndex (K : ℕ) := Option (Fin 2 × {o : Fin K // o.val ≠ 0})
abbrev SliwaSeventhFacet.ProductIndex (K : ℕ) := SiteIndex K × SiteIndex K × SiteIndex K

def SliwaSeventhFacet.siteIndicator {K : ℕ} (x : Fin 2) (a : Fin K) (v : Site K) : ℝ :=
  if v x = a then 1 else 0

def SliwaSeventhFacet.siteColumn {K : ℕ} (i : SiteIndex K) (v : Site K) : ℝ :=
  match i with
  | none => 1
  | some (x,a) => siteIndicator x a.val v

def SliwaSeventhFacet.productColumn {K : ℕ} (i : ProductIndex K) (a : Strategy K) : ℝ :=
  siteColumn i.1 a.1 * (siteColumn i.2.1 a.2.1 * siteColumn i.2.2 a.2.2)

private def zeroSite (K : ℕ) (hK : 0 < K) : Site K := fun _ => ⟨0,hK⟩

private theorem siteColumn_zero {K : ℕ} (hK : 0 < K) (i : SiteIndex K) :
    siteColumn i (zeroSite K hK) = if i = none then 1 else 0 := by
  rcases i with _ | ⟨x,a⟩
  · rfl
  · have hh : zeroSite K hK x ≠ a.val := by
      intro h
      exact a.property (congrArg Fin.val h).symm
    simp [siteColumn,siteIndicator,hh]

private theorem siteColumn_single {K : ℕ} (hK : 0 < K)
    (x : Fin 2) (a : {o : Fin K // o.val ≠ 0}) (i : SiteIndex K) :
    siteColumn i (Function.update (zeroSite K hK) x a.val) =
      (if i = none then 1 else 0)+(if i = some (x,a) then 1 else 0) := by
  rcases i with _ | ⟨y,b⟩
  · simp [siteColumn]
  · by_cases hy : y=x
    · subst y
      simp [siteColumn,siteIndicator,Subtype.ext_iff,eq_comm]
    · have hh : zeroSite K hK y ≠ b.val := by
        intro h
        exact b.property (congrArg Fin.val h).symm
      simp [siteColumn,siteIndicator,hy,hh]

theorem SliwaSeventhFacet.siteColumn_independent {K : ℕ} (hK : 0 < K) :
    LinearIndependent ℝ (siteColumn (K := K)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c h
  have hz := congrFun h (zeroSite K hK)
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,siteColumn_zero hK,mul_ite,
    mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true,Pi.zero_apply] at hz
  intro i
  cases i with
  | none => exact hz
  | some b =>
    obtain ⟨x,a⟩ := b
    have he := congrFun h (Function.update (zeroSite K hK) x a.val)
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,siteColumn_single hK,
      mul_add,mul_ite,mul_one,mul_zero,Finset.sum_add_distrib,Finset.sum_ite_eq',
      Finset.mem_univ,ite_true,Pi.zero_apply,hz,zero_add] at he
    exact he

private theorem linearIndependent_prod_fun {ι κ X Y : Type*} [Fintype ι] [Fintype κ]
    (f : ι → X → ℝ) (g : κ → Y → ℝ)
    (hf : LinearIndependent ℝ f) (hg : LinearIndependent ℝ g) :
    LinearIndependent ℝ (fun i : ι × κ => fun z : X × Y => f i.1 z.1 * g i.2 z.2) := by
  classical
  rw [Fintype.linearIndependent_iff] at hf hg ⊢
  intro c h
  have he (y : Y) : ∑ i, (∑ j, c (i,j) * g j y) • f i = 0 := by
    funext x
    have hh := congrFun h (x,y)
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hh ⊢
    rw [Fintype.sum_prod_type] at hh
    simpa only [Finset.sum_mul,← mul_assoc,mul_right_comm] using hh
  rintro ⟨i,j⟩
  have hz : ∑ k, c (i,k) • g k = 0 := by
    funext y
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using hf _ (he y) i
  exact hg _ hz j

theorem SliwaSeventhFacet.productColumn_independent {K : ℕ} (hK : 0 < K) :
    LinearIndependent ℝ (productColumn (K := K)) :=
  linearIndependent_prod_fun _ _ (siteColumn_independent hK)
    (linearIndependent_prod_fun _ _ (siteColumn_independent hK) (siteColumn_independent hK))

theorem SliwaSeventhFacet.vertex_factorization {K : ℕ} (a : Strategy K) (m : Settings)
    (o : Outcomes K) :
    vertex a m o = siteIndicator m.1 o.1 a.1 *
      (siteIndicator m.2.1 o.2.1 a.2.1 * siteIndicator m.2.2 o.2.2 a.2.2) := by
  by_cases h₁ : a.1 m.1 = o.1 <;> by_cases h₂ : a.2.1 m.2.1 = o.2.1 <;>
    by_cases h₃ : a.2.2 m.2.2 = o.2.2 <;> simp [vertex,siteIndicator,h₁,h₂,h₃]
