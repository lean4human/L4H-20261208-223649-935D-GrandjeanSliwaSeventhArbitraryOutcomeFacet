import RepeatedDiagonal

open SliwaSeventhFacet

theorem SliwaSeventhFacet.repeated_axis_first {F : Type*} [Field F]
    (y : F) (hy : y≠0) (hy₁ : y≠1) (f g A B C P Q R : ℕ → F) (N : ℕ)
    (hf : ∀ j, 1 ≤ j → j ≤ N → f j=0) (hg : ∀ j, 1 ≤ j → j ≤ N → g j=0)
    (hz : ∀ e, chartSum e ≤ N → distinctChart y 1 1 f g A B C P Q R e=0)
    (i : ℕ) (hi : i+2≤N) (hN : 3≤N) : A (i+1)=A i ∧ P (i+1)=P i := by
  have h (j : ℕ) (hp : 1 ≤ i+j) (hk : i+1+j≤N) :
      y^j*(A (i+1)-A i)+(P (i+1)-P i)=0 := by
    have h₀ := hz (i,j,0) (by change i+j+0≤N; omega)
    have h₁ := hz (i+1,j,0) (by change i+1+j+0≤N; omega)
    have e₀ := hf (i+j) hp (by omega)
    have e₁ := hf (i+1+j) (by omega) hk
    have e₂ := hg (i+j) hp (by omega)
    have e₃ := hg (i+1+j) (by omega) hk
    simp [repeated_chart,chartSum,e₀,e₁,e₂,e₃] at h₀ h₁
    linear_combination h₁-h₀
  let j := if i=0 then 1 else 0
  have hj₁ : 1 ≤ i+j := by dsimp [j]; split <;> omega
  have hj₂ : i+1+(j+1)≤N := by dsimp [j]; split <;> omega
  have hr₁ := h j hj₁ (by omega)
  have hr₂ := h (j+1) (by omega) hj₂
  rw [pow_succ] at hr₂
  have hA : A (i+1)-A i=0 := by
    have he : (y^j*(y-1))*(A (i+1)-A i)=0 := by linear_combination hr₂-hr₁
    exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (pow_ne_zero _ hy) (sub_ne_zero.mpr hy₁))
  rw [hA,mul_zero,zero_add] at hr₁
  exact ⟨sub_eq_zero.mp hA,sub_eq_zero.mp hr₁⟩

private theorem rotate_total (e : Triple ℕ) : chartSum (e.2.2,e.1,e.2.1)=chartSum e := by
  simp [chartSum,Nat.add_comm,Nat.add_left_comm]

private theorem rotate_chart {F : Type*} [CommRing F]
    (a b c : F) (f g A B C P Q R : ℕ → F) (e : Triple ℕ) :
    distinctChart b c a f g B C A Q R P e =
      distinctChart a b c f g A B C P Q R (e.2.2,e.1,e.2.1) := by
  unfold distinctChart
  rw [rotate_total]
  dsimp
  ring

theorem SliwaSeventhFacet.repeated_axes_other {F : Type*} [Field F]
    (y : F) (hy₁ : y≠1) (f g A B C P Q R : ℕ → F) (N : ℕ)
    (hf : ∀ j, 1 ≤ j → j ≤ N → f j=0) (hg : ∀ j, 1 ≤ j → j ≤ N → g j=0)
    (hz : ∀ e, chartSum e ≤ N → distinctChart y 1 1 f g A B C P Q R e=0)
    (i : ℕ) (hi : i+3≤N) :
    axisQuadratic 1 y B i=0 ∧ axisQuadratic 1 y Q i=0 ∧
    axisQuadratic 1 y C i=0 ∧ axisQuadratic 1 y R i=0 := by
  have h₁ (e : Triple ℕ) (he : chartSum e≤N) :
      distinctChart 1 1 y f g B C A Q R P e=0 := by
    rw [rotate_chart]
    exact hz _ (by rwa [rotate_total])
  have h₂ (e : Triple ℕ) (he : chartSum e≤N) :
      distinctChart 1 y 1 f g C A B R P Q e=0 := by
    rw [rotate_chart]
    exact h₁ _ (by rwa [rotate_total])
  have h₃ := distinctChart_X_recurrences 1 1 y one_ne_zero (Ne.symm hy₁)
    f g B C A Q R P N hf hg h₁ i hi
  have h₄ := distinctChart_X_recurrences 1 y 1 one_ne_zero hy₁
    f g C A B R P Q N hf hg h₂ i hi
  have he (F' : ℕ → F) : axisQuadratic 1 y F' i=axisQuadratic y 1 F' i := by
    unfold axisQuadratic weightedFilter
    ring
  exact ⟨h₃.1,h₃.2,he C ▸ h₄.1,he R ▸ h₄.2⟩

theorem SliwaSeventhFacet.repeated_axis_first_constant {F : Type*} [Field F]
    (y : F) (hy : y≠0) (hy₁ : y≠1) (f g A B C P Q R : ℕ → F) (N : ℕ) (hN : 3≤N)
    (hf : ∀ j, 1 ≤ j → j ≤ N → f j=0) (hg : ∀ j, 1 ≤ j → j ≤ N → g j=0)
    (hz : ∀ e, chartSum e ≤ N → distinctChart y 1 1 f g A B C P Q R e=0)
    (i : ℕ) (hi : i+1≤N) : A i=A 0 ∧ P i=P 0 := by
  induction i with
  | zero => exact ⟨rfl,rfl⟩
  | succ i ih =>
    have h := repeated_axis_first y hy hy₁ f g A B C P Q R N hf hg hz i (by omega) hN
    have h' := ih (by omega)
    exact ⟨h.1.trans h'.1,h.2.trans h'.2⟩
