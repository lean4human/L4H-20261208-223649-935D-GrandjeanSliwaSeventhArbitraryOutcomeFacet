import DistinctAxisFilter

open SliwaSeventhFacet

private def rot (e : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (e.2.2,e.1,e.2.1)

private theorem rot_total (e : ℕ × ℕ × ℕ) : chartSum (rot e)=chartSum e := by
  simp [chartSum,rot,Nat.add_comm,Nat.add_left_comm]

private theorem rot_chart {F : Type*} [CommRing F]
    (a b c : F) (f g A B C P Q R : ℕ → F) (e : ℕ × ℕ × ℕ) :
    distinctChart b c a f g B C A Q R P e =
      distinctChart a b c f g A B C P Q R (rot e) := by
  unfold distinctChart
  rw [rot_total]
  dsimp only [rot]
  ring

theorem SliwaSeventhFacet.distinctChart_all_axis_recurrences {F : Type*} [Field F]
    (a b c : F) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (f g A B C P Q R : ℕ → F) (N : ℕ)
    (hf : ∀ j, 1 ≤ j → j ≤ N → f j=0)
    (hg : ∀ j, 1 ≤ j → j ≤ N → g j=0)
    (hz : ∀ e, chartSum e ≤ N → distinctChart a b c f g A B C P Q R e=0)
    (i : ℕ) (hi : i+3≤N) :
    (axisQuadratic b c A i=0 ∧ axisQuadratic b c P i=0) ∧
    (axisQuadratic c a B i=0 ∧ axisQuadratic c a Q i=0) ∧
    (axisQuadratic a b C i=0 ∧ axisQuadratic a b R i=0) := by
  have h₁ (e : ℕ × ℕ × ℕ) (he : chartSum e ≤ N) :
      distinctChart b c a f g B C A Q R P e=0 := by
    rw [rot_chart]
    exact hz _ (by simpa only [rot_total] using he)
  have h₂ (e : ℕ × ℕ × ℕ) (he : chartSum e ≤ N) :
      distinctChart c a b f g C A B R P Q e=0 := by
    rw [rot_chart]
    exact h₁ _ (by simpa only [rot_total] using he)
  exact ⟨distinctChart_X_recurrences a b c ha hbc _ _ _ _ _ _ _ _ N hf hg hz i hi,
    distinctChart_X_recurrences b c a hb hac.symm _ _ _ _ _ _ _ _ N hf hg h₁ i hi,
    distinctChart_X_recurrences c a b hc hab _ _ _ _ _ _ _ _ N hf hg h₂ i hi⟩

theorem SliwaSeventhFacet.quadratic_interpolation {F : Type*} [Field F] (a b : F) (hab : a ≠ b)
    (f : ℕ → F) (N : ℕ) (hr : ∀ i, i+2≤N → axisQuadratic a b f i=0) :
    ∃ A B : F, ∀ i, i ≤ N → f i = A*a^i+B*b^i := by
  let A := (f 1-b*f 0)/(a-b)
  let B := f 0-A
  let g (i : ℕ) := A*a^i+B*b^i
  have h0 : f 0=g 0 := by simp [g,B]
  have h1 : f 1=g 1 := by
    simp only [g,pow_one,B,A]
    field_simp [sub_ne_zero.mpr hab]
    ring
  have he (i : ℕ) :
      axisQuadratic a b f i=f (i+2)-(a+b)*f (i+1)+a*b*f i := by
    unfold axisQuadratic weightedFilter
    ring
  have hg (i : ℕ) : g (i+2)-(a+b)*g (i+1)+a*b*g i=0 := by
    simp only [g,pow_add,pow_one]
    ring
  refine ⟨A,B,?_⟩
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    by_cases hl : i<2
    · have h : i=0 ∨ i=1 := by omega
      rcases h with rfl | rfl
      · exact h0
      · exact h1
    · have hh := hr (i-2) (by omega)
      have hi₂ : i-2+2=i := by omega
      rw [he,hi₂,ih (i-2) (by omega) (by omega),ih (i-2+1) (by omega) (by omega)] at hh
      have h := hg (i-2)
      rw [hi₂] at h
      linear_combination hh-h
