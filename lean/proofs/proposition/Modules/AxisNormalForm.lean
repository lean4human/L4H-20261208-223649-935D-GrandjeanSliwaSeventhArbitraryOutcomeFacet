import DiagonalNormalForm

open scoped BigOperators
open SliwaSeventhFacet

theorem SliwaSeventhFacet.cyclicChar_at_val {K : ℕ} [NeZero K] (r x : ZMod K) :
    cyclicChar r x = (cyclicChar r 1)^x.val := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  exact cyclicChar_nat r x.val

theorem SliwaSeventhFacet.val_zero_iff {K : ℕ} [NeZero K] (x : ZMod K) :
    x.val=0 ↔ x=0 := by
  constructor
  · intro h
    rw [← ZMod.natCast_zmod_val x,h,Nat.cast_zero]
  · rintro rfl
    exact ZMod.val_zero

private theorem character_inj {K : ℕ} [NeZero K] :
    Function.Injective (fun q : ZMod K => cyclicChar q 1) := by
  intro a b h
  apply ZMod.injective_stdAddChar
  simpa [cyclicChar] using h

private theorem quadratic_to_cyclic {K : ℕ} [NeZero K]
    (p q : ZMod K) (hpq : p≠q) (f : ZMod K → ℂ)
    (hr : ∀ i, i+3≤K-1 →
      axisQuadratic (cyclicChar p 1) (cyclicChar q 1) (fun x => f x) i=0) :
    ∃ A B : ℂ, ∀ x : ZMod K, x.val≤K-2 →
      f x=frequencyExp p A x+frequencyExp q B x := by
  by_cases hK : 2 ≤ K
  · obtain ⟨A,B,h⟩ := quadratic_interpolation (cyclicChar p 1) (cyclicChar q 1)
      (fun h => hpq (character_inj h)) (fun x => f x) (K-2) (fun i hi => hr i (by omega))
    refine ⟨A,B,fun x hx => ?_⟩
    have h' := h x.val hx
    rw [ZMod.natCast_zmod_val] at h'
    unfold frequencyExp
    rw [cyclicChar_at_val p x, cyclicChar_at_val q x]
    simpa only [mul_comm] using h'
  · have hK' : K=1 := by have := NeZero.ne K; omega
    subst K
    exact False.elim (hpq (Subsingleton.elim _ _))

theorem SliwaSeventhFacet.sector_distinct_axis_exp {K : ℕ} [NeZero K]
    (q : Triple (ZMod K)) (h₁ : q.1≠q.2.1) (h₂ : q.1≠q.2.2) (h₃ : q.2.1≠q.2.2)
    (F : SectorSeq K) (hdiag : ∀ x ≠ 0, F.f x=0 ∧ F.g x=0)
    (hz : ∀ e : Triple ℕ, chartSum e<K →
      distinctChart (cyclicChar q.1 1) (cyclicChar q.2.1 1) (cyclicChar q.2.2 1)
        (fun x => F.f x) (fun x => F.g x) (fun x => F.A x) (fun x => F.B x) (fun x => F.C x)
        (fun x => F.P x) (fun x => F.Q x) (fun x => F.R x) e=0) :
    ∃ A₁ A₂ B₁ B₂ C₁ C₂ P₁ P₂ Q₁ Q₂ R₁ R₂ : ℂ,
      ∀ x : ZMod K, x.val ≤ K-2 →
        F.A x=frequencyExp q.2.1 A₁ x+frequencyExp q.2.2 A₂ x ∧
        F.B x=frequencyExp q.1 B₁ x+frequencyExp q.2.2 B₂ x ∧
        F.C x=frequencyExp q.1 C₁ x+frequencyExp q.2.1 C₂ x ∧
        F.P x=frequencyExp q.2.1 P₁ x+frequencyExp q.2.2 P₂ x ∧
        F.Q x=frequencyExp q.1 Q₁ x+frequencyExp q.2.2 Q₂ x ∧
        F.R x=frequencyExp q.1 R₁ x+frequencyExp q.2.1 R₂ x := by
  let a := cyclicChar q.1 1
  let b := cyclicChar q.2.1 1
  let c := cyclicChar q.2.2 1
  have hnz (i : ℕ) (hi : 1 ≤ i) (hk : i ≤ K-1) : (i:ZMod K)≠0 := by
    intro he
    have hv := (val_zero_iff (i : ZMod K)).mpr he
    rw [ZMod.val_natCast_of_lt (show i < K by have := NeZero.ne K; omega)] at hv
    omega
  have hr (i : ℕ) (hi : i+3≤K-1) :=
    distinctChart_all_axis_recurrences a b c (cyclicChar_ne_zero _ _) (cyclicChar_ne_zero _ _)
      (cyclicChar_ne_zero _ _) (fun he => h₁ (character_inj he)) (fun he => h₂ (character_inj he))
      (fun he => h₃ (character_inj he)) (fun x => F.f x) (fun x => F.g x)
      (fun x => F.A x) (fun x => F.B x) (fun x => F.C x) (fun x => F.P x) (fun x => F.Q x)
      (fun x => F.R x) (K-1) (fun j hj hk => (hdiag _ (hnz j hj hk)).1)
      (fun j hj hk => (hdiag _ (hnz j hj hk)).2) (fun e he => hz e (by omega)) i hi
  have hs (u v : ℂ) (g : ℕ → ℂ) (i : ℕ) :
      axisQuadratic u v g i = axisQuadratic v u g i := by unfold axisQuadratic weightedFilter; ring
  obtain ⟨A₁,A₂,hA⟩ := quadratic_to_cyclic q.2.1 q.2.2 h₃ F.A (fun i hi => (hr i hi).1.1)
  obtain ⟨B₁,B₂,hB⟩ := quadratic_to_cyclic q.1 q.2.2 h₂ F.B (fun i hi => by rw [hs]; exact (hr i hi).2.1.1)
  obtain ⟨C₁,C₂,hC⟩ := quadratic_to_cyclic q.1 q.2.1 h₁ F.C (fun i hi => (hr i hi).2.2.1)
  obtain ⟨P₁,P₂,hP⟩ := quadratic_to_cyclic q.2.1 q.2.2 h₃ F.P (fun i hi => (hr i hi).1.2)
  obtain ⟨Q₁,Q₂,hQ⟩ := quadratic_to_cyclic q.1 q.2.2 h₂ F.Q (fun i hi => by rw [hs]; exact (hr i hi).2.1.2)
  obtain ⟨R₁,R₂,hR⟩ := quadratic_to_cyclic q.1 q.2.1 h₁ F.R (fun i hi => (hr i hi).2.2.2)
  exact ⟨A₁,A₂,B₁,B₂,C₁,C₂,P₁,P₂,Q₁,Q₂,R₁,R₂,
    fun x hx => ⟨hA x hx,hB x hx,hC x hx,hP x hx,hQ x hx,hR x hx⟩⟩
