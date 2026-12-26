import TrivialCharts

open SliwaSeventhFacet

private theorem affine_of_forward_difference {F : Type*} [Field F] [CharZero F]
    (f : ℕ → F) (c : F) (N : ℕ)
    (h : ∀ x, x < N → f (x+1)-f x=c) :
    ∀ x, x ≤ N → f x = f 0 + (x:F)*c := by
  intro x
  induction x with
  | zero => intro _; simp
  | succ x ih =>
    intro hx
    have h₁ := h x (by omega)
    rw [ih (by omega)] at h₁
    push_cast
    linear_combination h₁

/-- If the sum of three coordinate functions on a bounded integer simplex
depends only on the total, the three functions are affine with a common slope. -/
theorem SliwaSeventhFacet.three_summands_affine {F : Type*} [Field F] [CharZero F]
    (A B C φ : ℕ → F) (N : ℕ)
    (h : ∀ x y z, x+y+z ≤ N → A x+B y+C z=φ (x+y+z)) :
    ∃ c : F, ∀ x, x ≤ N →
      A x=A 0+(x:F)*c ∧ B x=B 0+(x:F)*c ∧ C x=C 0+(x:F)*c := by
  let c := B 1-B 0
  refine ⟨c,?_⟩
  have hdA (x : ℕ) (hx : x < N) : A (x+1)-A x=c := by
    have h₁ := h (x+1) 0 0 (by omega)
    have h₂ := h x 1 0 (by omega)
    simp only [Nat.add_zero] at h₁ h₂
    change A (x+1)-A x=B 1-B 0
    linear_combination h₁-h₂
  have hdB (x : ℕ) (hx : x < N) : B (x+1)-B x=c := by
    have h₁ := h 0 (x+1) 0 (by omega)
    have h₂ := h 1 x 0 (by omega)
    simp only [Nat.add_zero,Nat.zero_add,Nat.add_comm 1 x] at h₁ h₂
    linear_combination h₁-h₂+hdA 0 (by omega)
  have hdC (x : ℕ) (hx : x < N) : C (x+1)-C x=c := by
    have h₁ := h 0 0 (x+1) (by omega)
    have h₂ := h 0 1 x (by omega)
    simp only [Nat.add_zero,Nat.zero_add,Nat.add_comm 1 x] at h₁ h₂
    change C (x+1)-C x=B 1-B 0
    linear_combination h₁-h₂
  intro x hx
  exact ⟨affine_of_forward_difference A c N hdA x hx,
    affine_of_forward_difference B c N hdB x hx,affine_of_forward_difference C c N hdC x hx⟩

theorem SliwaSeventhFacet.quadratic_of_affine_difference {F : Type*} [Field F] [CharZero F]
    (f : ℕ → F) (a b : F) (N : ℕ)
    (h : ∀ x, x < N → f (x+1)-f x=a+b*(x:F)) :
    ∀ x, x ≤ N → f x = f 0+a*(x:F)+b*(x:F)*((x:F)-1)/2 := by
  intro x
  induction x with
  | zero => intro _; simp
  | succ x ih =>
    intro hx
    have h₁ := h x (by omega)
    rw [ih (by omega)] at h₁
    push_cast
    linear_combination h₁
