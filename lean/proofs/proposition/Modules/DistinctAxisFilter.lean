import DistinctDiagonal

open SliwaSeventhFacet

def SliwaSeventhFacet.axisQuadratic {F : Type*} [Ring F] (b c : F) (A : ℕ → F) (i : ℕ) : F :=
  weightedFilter 1 b (weightedFilter 1 c A) i

private theorem shiftX_total (p : ℕ × ℕ × ℕ) : chartSum (stepX p)=chartSum p+1 := by
  simp only [chartSum,stepX]
  omega

private theorem axisQuad_kill {F : Type*} [CommRing F] (b c : F)
    (H : ℕ × ℕ × ℕ → F) (r : F) (hr : r=b ∨ r=c) (hH : ∀ e, H (stepX e)=r*H e) :
    shiftFilter stepX b (shiftFilter stepX c H)=0 := by
  rcases hr with rfl | rfl
  · rw [shiftFilter_commute stepX stepX (fun _ => rfl),shiftFilter_eigen stepX _ _ hH]
    funext e
    simp [shiftFilter]
  · rw [shiftFilter_eigen stepX _ _ hH]
    funext e
    simp [shiftFilter]

theorem SliwaSeventhFacet.distinctChart_X_filtered {F : Type*} [Field F]
    (a b c : F) (f g A B C P Q R : ℕ → F) (e : ℕ × ℕ × ℕ)
    (hf : ∀ j, chartSum e ≤ j → j ≤ chartSum e+2 → f j=0)
    (hg : ∀ j, chartSum e ≤ j → j ≤ chartSum e+2 → g j=0) :
    shiftFilter stepX b (shiftFilter stepX c (distinctChart a b c f g A B C P Q R)) e =
      a^e.2.1*a^e.2.2*axisQuadratic b c A e.1 +
      c^e.2.1*b^e.2.2*axisQuadratic b c P e.1 := by
  have hadd (F₁ F₂ : ℕ × ℕ × ℕ → F) :
      shiftFilter stepX b (shiftFilter stepX c (F₁+F₂)) =
        shiftFilter stepX b (shiftFilter stepX c F₁)+shiftFilter stepX b (shiftFilter stepX c F₂) := by
    simp only [shiftFilter_combine]
  have hB := axisQuad_kill b c (fun v => b^v.1*b^v.2.2*B v.2.1) b (Or.inl rfl)
    (fun v => by simp only [stepX,pow_succ]; ring)
  have hC := axisQuad_kill b c (fun v => c^v.1*c^v.2.1*C v.2.2) c (Or.inr rfl)
    (fun v => by simp only [stepX,pow_succ]; ring)
  have hQ := axisQuad_kill b c (fun v => c^v.1*a^v.2.2*Q v.2.1) c (Or.inr rfl)
    (fun v => by simp only [stepX,pow_succ]; ring)
  have hR := axisQuad_kill b c (fun v => b^v.1*a^v.2.1*R v.2.2) b (Or.inl rfl)
    (fun v => by simp only [stepX,pow_succ]; ring)
  change shiftFilter stepX b (shiftFilter stepX c
    (((fun v => f (chartSum v)) +
        (fun v => (b*c)^v.1*(a*c)^v.2.1*(a*b)^v.2.2*g (chartSum v))) +
      (((fun v => a^v.2.1*a^v.2.2*A v.1)+(fun v => b^v.1*b^v.2.2*B v.2.1))+
        (fun v => c^v.1*c^v.2.1*C v.2.2)) +
      (((fun v => c^v.2.1*b^v.2.2*P v.1)+(fun v => c^v.1*a^v.2.2*Q v.2.1))+
        (fun v => b^v.1*a^v.2.1*R v.2.2)))) e = _
  simp only [hadd,hB,hC,hQ,hR,Pi.add_apply,add_zero]
  have hf₀ := hf (chartSum e) le_rfl (by omega)
  have hf₁ := hf (chartSum e+1) (by omega) (by omega)
  have hf₂ := hf (chartSum e+1+1) (by omega) (by omega)
  have hg₀ := hg (chartSum e) le_rfl (by omega)
  have hg₁ := hg (chartSum e+1) (by omega) (by omega)
  have hg₂ := hg (chartSum e+1+1) (by omega) (by omega)
  simp only [shiftFilter,shiftX_total,hf₀,hf₁,hf₂,hg₀,hg₁,hg₂,mul_zero,sub_zero,zero_add,
    axisQuadratic,weightedFilter,one_mul]
  dsimp only [stepX]
  ring

theorem SliwaSeventhFacet.distinctChart_X_recurrences {F : Type*} [Field F]
    (a b c : F) (ha : a ≠ 0) (hbc : b ≠ c)
    (f g A B C P Q R : ℕ → F) (N : ℕ)
    (hf : ∀ j, 1 ≤ j → j ≤ N → f j=0)
    (hg : ∀ j, 1 ≤ j → j ≤ N → g j=0)
    (hz : ∀ e, chartSum e ≤ N → distinctChart a b c f g A B C P Q R e=0)
    (i : ℕ) (hi : i+3≤N) :
    axisQuadratic b c A i=0 ∧ axisQuadratic b c P i=0 := by
  have h (e : ℕ × ℕ × ℕ) (he₁ : 1≤chartSum e) (he₂ : chartSum e+2≤N) :
      a^e.2.1*a^e.2.2*axisQuadratic b c A e.1 +
        c^e.2.1*b^e.2.2*axisQuadratic b c P e.1=0 := by
    rw [← distinctChart_X_filtered a b c f g A B C P Q R e
      (fun j h₁ h₂ => hf j (by omega) (by omega)) (fun j h₁ h₂ => hg j (by omega) (by omega))]
    have h₀ := hz e (by omega)
    have h₁ := hz (stepX e) (by rw [shiftX_total]; omega)
    have h₂ := hz (stepX (stepX e)) (by rw [shiftX_total,shiftX_total]; omega)
    simp only [shiftFilter,h₀,h₁,h₂,mul_zero,sub_zero]
  have h₁ : a*axisQuadratic b c A i+c*axisQuadratic b c P i=0 := by
    simpa using h (i,1,0) (by change 1 ≤ i+1+0; omega) (by change i+1+0+2≤N; omega)
  have h₂ : a*axisQuadratic b c A i+b*axisQuadratic b c P i=0 := by
    simpa using h (i,0,1) (by change 1 ≤ i+0+1; omega) (by change i+0+1+2≤N; omega)
  have hP : axisQuadratic b c P i=0 := by
    have he : (b-c)*axisQuadratic b c P i=0 := by linear_combination h₂-h₁
    exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hbc)
  rw [hP,mul_zero,add_zero] at h₁
  exact ⟨(mul_eq_zero.mp h₁).resolve_left ha,hP⟩
