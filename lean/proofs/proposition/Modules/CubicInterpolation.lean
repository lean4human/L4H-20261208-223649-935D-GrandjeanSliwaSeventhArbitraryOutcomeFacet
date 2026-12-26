import DistinctCubicFilter
import Mathlib.LinearAlgebra.Vandermonde

open scoped BigOperators
open SliwaSeventhFacet

theorem SliwaSeventhFacet.weightedCubic_expand {F : Type*} [CommRing F]
    (u v w a b c : F) (f : ℕ → F) (i : ℕ) :
    weightedFilter u a (weightedFilter v b (weightedFilter w c f)) i =
      (u*v*w)*f (i+3) - (a*v*w+u*b*w+u*v*c)*f (i+2) +
        (a*b*w+a*v*c+u*b*c)*f (i+1) - a*b*c*f i := by
  unfold weightedFilter
  ring

theorem SliwaSeventhFacet.weightedFilter_geom {F : Type*} [CommRing F]
    (u r z : F) (i : ℕ) :
    weightedFilter u r (fun j => z^j) i = (u*z-r)*z^i := by
  unfold weightedFilter
  simp only [pow_succ]
  ring

private theorem weightedFilter_sum {F : Type*} [CommRing F] {I : Type*} [Fintype I]
    (u r : F) (f : I → ℕ → F) (i : ℕ) :
    weightedFilter u r (fun n => ∑ j, f j n) i = ∑ j, weightedFilter u r (f j) i := by
  simp only [weightedFilter,Finset.mul_sum,Finset.sum_sub_distrib]

theorem SliwaSeventhFacet.cubic_interpolation {F : Type*} [Field F] (roots : Fin 3 → F)
    (hroots : Function.Injective roots) (hzero : ∀ j, roots j ≠ 0)
    (a b c u v w : F) (hlead : u*v*w ≠ 0)
    (hcoeff : ∀ j, (u*roots j-a)*(v*roots j-b)*(w*roots j-c)=0)
    (f : ℕ → F) (l N : ℕ)
    (hrec : ∀ i, l ≤ i → i+3 ≤ N →
      weightedFilter u a (weightedFilter v b (weightedFilter w c f)) i=0) :
    ∃ α : Fin 3 → F, ∀ i, l ≤ i → i ≤ N → f i = ∑ j, α j*(roots j)^i := by
  let M := (Matrix.vandermonde roots).transpose
  have hd : M.det ≠ 0 := by
    unfold M
    rw [Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hroots
  have hs : Function.Surjective M.mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hd))
  obtain ⟨z,hz⟩ := hs (fun j => f (l+j.val))
  let α (j : Fin 3) := z j/(roots j)^l
  let g (i : ℕ) := ∑ j, α j*(roots j)^i
  have hinit (j : Fin 3) : f (l+j.val)=g (l+j.val) := by
    have hh := congrFun hz j
    change (∑ k : Fin 3, M j k*z k) = f (l+j.val) at hh
    rw [← hh]
    apply Finset.sum_congr rfl
    intro k _
    simp only [α,M,Matrix.transpose_apply,Matrix.vandermonde_apply,pow_add]
    field_simp [hzero k]
  have hgeom (i : ℕ) :
      weightedFilter u a (weightedFilter v b (weightedFilter w c g)) i=0 := by
    have he (j : Fin 3) :
        weightedFilter u a (weightedFilter v b (weightedFilter w c (fun n => α j*(roots j)^n))) i =
          α j*((u*roots j-a)*(v*roots j-b)*(w*roots j-c))*(roots j)^i := by
      unfold weightedFilter
      simp only [pow_add,pow_one]
      ring
    have hh :
        weightedFilter u a (weightedFilter v b (weightedFilter w c g)) i =
          ∑ j, weightedFilter u a (weightedFilter v b (weightedFilter w c
            (fun n => α j*(roots j)^n))) i := by
      simp only [weightedCubic_expand,g,Finset.mul_sum,Finset.sum_sub_distrib,
        Finset.sum_add_distrib]
    rw [hh]
    simp only [he,hcoeff,mul_zero,zero_mul,Finset.sum_const_zero]
  refine ⟨α,?_⟩
  have all (d : ℕ) (hdN : l+d≤N) : f (l+d)=g (l+d) := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      by_cases hsmall : d<3
      · exact hinit ⟨d,hsmall⟩
      · have he : l+(d-3)+3=l+d := by omega
        have h₁ := hrec (l+(d-3)) (by omega) (by omega)
        have h₂ := hgeom (l+(d-3))
        rw [weightedCubic_expand,he] at h₁ h₂
        have e₀ := ih (d-3) (by omega) (by omega)
        have e₁ := ih (d-3+1) (by omega) (by omega)
        have e₂ := ih (d-3+2) (by omega) (by omega)
        rw [← Nat.add_assoc] at e₁ e₂
        rw [e₀,e₁,e₂] at h₁
        apply mul_left_cancel₀ hlead
        linear_combination h₁-h₂
  intro i hi hI
  simpa only [Nat.add_sub_of_le hi] using all (i-l) (by omega)
