import DeterministicSlack

open SliwaSeventhFacet

theorem SliwaSeventhFacet.residue_left_value (M s : ℤ) (hM : 1 < M)
    (hs : 0 ≤ s ∧ s < M) :
    2*(s%M)+2*((-s-1)%M)+((-s)%M) = 3*M-2-s-M*(if s=0 then 1 else 0) := by
  rw [Int.emod_eq_of_lt hs.1 hs.2,residue_neg_sub_one _ _ hs,residue_neg _ _ (by omega) hs]
  ring

theorem SliwaSeventhFacet.residue_right_value (M t : ℤ) (hM : 1 < M)
    (ht : 0 ≤ t ∧ t < M) :
    3*((-t-1)%M)+((t-1)%M)+(t%M) = 3*M-4-t+M*(if t=0 then 1 else 0) := by
  rw [Int.emod_eq_of_lt ht.1 ht.2,residue_neg_sub_one _ _ ht,residue_sub_one _ _ hM ht]
  ring

theorem SliwaSeventhFacet.residue_mixed_value (M s : ℤ) (d : ℤ × ℤ × ℤ)
    (hs : 0 ≤ s ∧ s < M) (h₁ : 0 ≤ d.1 ∧ d.1 < M)
    (h₂ : 0 ≤ d.2.1 ∧ d.2.1 < M) (h₃ : 0 ≤ d.2.2 ∧ d.2.2 < M) :
    (s-d.1)%M+(s-d.2.1)%M+(s-d.2.2)%M =
      3*s-tripleTotal d+M*comparisons s d := by
  rw [residue_sub M s d.1 hs h₁,residue_sub M s d.2.1 hs h₂,residue_sub M s d.2.2 hs h₃]
  unfold comparisons tripleTotal
  ring

def SliwaSeventhFacet.integralSlack (s t j : ℤ) (d : ℤ × ℤ × ℤ) : ℤ :=
  comparisons s d+comparisons t d-2*j-(if s=0 then 1 else 0)+(if t=0 then 1 else 0)

private theorem residue_neg_affine (M S c : ℤ) : (-S-c)%M = (-(S%M)-c)%M := by
  exact ((Int.mod_modEq S M).neg.sub (Int.ModEq.refl c)).symm

private theorem residue_sub_affine (M S c : ℤ) : (S-c)%M = (S%M-c)%M := by
  conv_rhs => rw [Int.sub_emod, Int.emod_emod, ← Int.sub_emod]

theorem SliwaSeventhFacet.bellValue_vertex_slack {K : ℕ} (hK : 2 ≤ K) (a : Strategy K) :
    bellValue (vertex a) - 6*((K : ℝ)-1) =
      ((K : ℤ)*integralSlack (baseSum a) (otherSum a) (winding a) (partySums a) : ℤ) := by
  rcases residue_range (by omega : 0 < K) a with ⟨hs,ht,h₁,h₂,h₃⟩
  have hM : 1 < (K : ℤ) := by omega
  let s := baseSum a
  let t := otherSum a
  let d := partySums a
  let m := (K : ℤ)
  have hleft := residue_left_value m s hM hs
  have hright := residue_right_value m t hM ht
  have hmix₀ := residue_mixed_value m s d hs h₁ h₂ h₃
  have hmix₁ := residue_mixed_value m t d ht h₁ h₂ h₃
  have htotal := partySums_total a
  have hexpand : bellValue (vertex a) =
      ((2*(s%m)+2*((-s-1)%m)+((-s)%m) + (3*((-t-1)%m)+((t-1)%m)+(t%m)) +
        ((s-d.1)%m+(s-d.2.1)%m+(s-d.2.2)%m) +
        ((t-d.1)%m+(t-d.2.1)%m+(t-d.2.2)%m) : ℤ) : ℝ) := by
    unfold bellValue
    simp only [bracket_vertex, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    have hmixed (A B C X : ℤ) :
        (-X+B+C)%m = ((A+B+C)%m-((A+X)%m))%m := by
      rw [← Int.sub_emod]
      congr 1
      ring
    have hmixed' (A B C X : ℤ) :
        (B-X+C)%m = ((B+A+C)%m-((A+X)%m))%m := by
      rw [← Int.sub_emod]
      congr 1
      ring
    have hmixed'' (A B C X : ℤ) :
        (B+C-X)%m = ((B+C+A)%m-((A+X)%m))%m := by
      rw [← Int.sub_emod]
      congr 1
      ring
    have hneg (A B C : ℤ) :
        (-A-B-C-1)%m = (-((A+B+C)%m)-1)%m := by
      rw [← residue_neg_affine]
      congr 1
      ring
    have hneg' (A B C : ℤ) :
        (-A-B-C)%m = (-((A+B+C)%m))%m := by
      simpa [sub_zero] using (show (-A-B-C-0)%m = (-((A+B+C)%m)-0)%m by
        rw [← residue_neg_affine]; congr 1; ring)
    change _ = _
    have H₁ : (-((a.1 1 : ℤ))+(a.2.1 0 : ℤ)+(a.2.2 0 : ℤ))%m = (s-d.1)%m :=
      hmixed _ _ _ _
    have H₂ : ((a.1 0 : ℤ)-(a.2.1 1 : ℤ)+(a.2.2 0 : ℤ))%m = (s-d.2.1)%m := by
      exact hmixed' (a.2.1 0) (a.1 0) (a.2.2 0) (a.2.1 1)
    have H₃ : ((a.1 0 : ℤ)+(a.2.1 0 : ℤ)-(a.2.2 1 : ℤ))%m = (s-d.2.2)%m :=
      hmixed'' _ _ _ _
    have H₄ : (-((a.1 0 : ℤ))+(a.2.1 1 : ℤ)+(a.2.2 1 : ℤ))%m = (t-d.1)%m := by
      simpa only [d,partySums,t,otherSum,m,add_comm (a.1 0 : ℤ)] using hmixed (a.1 1) (a.2.1 1) (a.2.2 1) (a.1 0)
    have H₅ : ((a.1 1 : ℤ)-(a.2.1 0 : ℤ)+(a.2.2 1 : ℤ))%m = (t-d.2.1)%m := by
      simpa only [d,partySums,t,otherSum,m,add_comm (a.2.1 0 : ℤ)] using hmixed' (a.2.1 1) (a.1 1) (a.2.2 1) (a.2.1 0)
    have H₆ : ((a.1 1 : ℤ)+(a.2.1 1 : ℤ)-(a.2.2 0 : ℤ))%m = (t-d.2.2)%m := by
      simpa only [d,partySums,t,otherSum,m,add_comm (a.2.2 0 : ℤ)] using hmixed'' (a.2.2 1) (a.1 1) (a.2.1 1) (a.2.2 0)
    change _ = _
    rw [H₁,H₂,H₃,H₄,H₅,H₆,hneg,hneg,hneg']
    rw [residue_sub_affine m ((a.1 1 : ℤ)+(a.2.1 1 : ℤ)+(a.2.2 1 : ℤ)) 1]
    simp only [s,t,baseSum,otherSum,m,Int.emod_emod]
    ring
  rw [hexpand,hleft,hright,hmix₀,hmix₁]
  have he : tripleTotal d = s+t+m*winding a := htotal
  rw [he]
  change _ = ((m*integralSlack s t (winding a) d : ℤ) : ℝ)
  have hcast : 6*((K : ℝ)-1) = ((6*(m-1) : ℤ) : ℝ) := by push_cast; rfl
  rw [hcast,← Int.cast_sub]
  congr 1
  unfold integralSlack
  ring
