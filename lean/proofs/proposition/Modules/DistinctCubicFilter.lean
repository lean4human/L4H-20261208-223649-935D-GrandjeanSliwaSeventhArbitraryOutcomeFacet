import ShiftRecurrence

open SliwaSeventhFacet

def SliwaSeventhFacet.distinctChart {F : Type*} [CommRing F] (a b c : F)
    (f g A B C P Q R : ℕ → F) (e : ℕ × ℕ × ℕ) : F :=
  f (chartSum e) + (b*c)^e.1*(a*c)^e.2.1*(a*b)^e.2.2*g (chartSum e) +
    (a^e.2.1*a^e.2.2*A e.1 + b^e.1*b^e.2.2*B e.2.1 + c^e.1*c^e.2.1*C e.2.2) +
    (c^e.2.1*b^e.2.2*P e.1 + c^e.1*a^e.2.2*Q e.2.1 + b^e.1*a^e.2.1*R e.2.2)

def SliwaSeventhFacet.weightedFilter {F : Type*} [Ring F] (u r : F)
    (f : ℕ → F) (i : ℕ) : F :=
  u*f (i+1)-r*f i

def SliwaSeventhFacet.diagonalCubic {F : Type*} [Ring F] (a b c : F) (f : ℕ → F) : ℕ → F :=
  weightedFilter 1 b (weightedFilter 1 c (weightedFilter 1 a f))

def SliwaSeventhFacet.twistedCubic {F : Type*} [Ring F] (a b c : F) (g : ℕ → F) : ℕ → F :=
  weightedFilter (b*c) b (weightedFilter (a*c) c (weightedFilter (a*b) a g))

theorem SliwaSeventhFacet.distinctChart_cubic_identity {F : Type*} [CommRing F]
    (a b c : F) (f g A B C P Q R : ℕ → F) (e : ℕ × ℕ × ℕ) :
    chartCubic a b c (distinctChart a b c f g A B C P Q R) e =
      diagonalCubic a b c f (chartSum e) +
        (b*c)^e.1*(a*c)^e.2.1*(a*b)^e.2.2*twistedCubic a b c g (chartSum e) := by
  have hadd (F₁ F₂ : ℕ × ℕ × ℕ → F) :
      chartCubic a b c (F₁+F₂) = chartCubic a b c F₁+chartCubic a b c F₂ := by
    unfold chartCubic
    simp only [shiftFilter_combine]
  have hA := chartCubic_axis_X a b c a a A (Or.inl rfl)
  have hB := chartCubic_axis_Y a b c b b B (Or.inr rfl)
  have hC := chartCubic_axis_Z a b c c c C (Or.inl rfl)
  have hP := chartCubic_axis_X a b c c b P (Or.inr rfl)
  have hQ := chartCubic_axis_Y a b c c a Q (Or.inl rfl)
  have hR := chartCubic_axis_Z a b c b a R (Or.inr rfl)
  change chartCubic a b c
    (((fun v => f (chartSum v)) +
        (fun v => (b*c)^v.1*(a*c)^v.2.1*(a*b)^v.2.2*g (chartSum v))) +
      (((fun v => a^v.2.1*a^v.2.2*A v.1)+(fun v => b^v.1*b^v.2.2*B v.2.1))+
        (fun v => c^v.1*c^v.2.1*C v.2.2)) +
      (((fun v => c^v.2.1*b^v.2.2*P v.1)+(fun v => c^v.1*a^v.2.2*Q v.2.1))+
        (fun v => b^v.1*a^v.2.1*R v.2.2))) e = _
  simp only [hadd,hA,hB,hC,hP,hQ,hR,Pi.add_apply,Pi.zero_apply,add_zero]
  have hX (p : ℕ × ℕ × ℕ) : chartSum (stepX p)=chartSum p+1 := by simp only [chartSum,stepX]; omega
  have hY (p : ℕ × ℕ × ℕ) : chartSum (stepY p)=chartSum p+1 := by simp only [chartSum,stepY]; omega
  have hZ (p : ℕ × ℕ × ℕ) : chartSum (stepZ p)=chartSum p+1 := by simp only [chartSum,stepZ]; omega
  simp only [chartCubic,shiftFilter,diagonalCubic,twistedCubic,weightedFilter,hX,hY,hZ,one_mul]
  dsimp only [stepX,stepY,stepZ]
  simp only [pow_succ]
  ring

theorem SliwaSeventhFacet.distinctChart_diagonal_recurrences {F : Type*} [Field F]
    (a b c : F) (hb : b≠0) (hc : c≠0) (hab : a≠b)
    (f g A B C P Q R : ℕ → F) (N : ℕ)
    (hz : ∀ e, chartSum e ≤ N → distinctChart a b c f g A B C P Q R e = 0)
    (E : ℕ) (hE : 1 ≤ E) (hEN : E+3≤N) :
    diagonalCubic a b c f E = 0 ∧ twistedCubic a b c g E = 0 := by
  have hbc : b*c ≠ a*c := by
    intro he
    exact hab (mul_right_cancel₀ hc he.symm)
  have h₁ := chartCubic_zero a b c _ N hz (E,0,0) (by simpa [chartSum] using hEN)
  have h₂ := chartCubic_zero a b c _ N hz (E-1,1,0)
    (by simpa [chartSum,Nat.sub_add_cancel hE] using hEN)
  rw [distinctChart_cubic_identity] at h₁ h₂
  have he : (E-1)+1=E := Nat.sub_add_cancel hE
  have h₁' : diagonalCubic a b c f E + (b*c)^E*twistedCubic a b c g E=0 := by
    simpa [chartSum] using h₁
  have h₂' : diagonalCubic a b c f E + (b*c)^(E-1)*(a*c)*twistedCubic a b c g E=0 := by
    simpa [chartSum,he] using h₂
  have hprod : (b*c)^(E-1)*(b*c-a*c)*twistedCubic a b c g E=0 := by
    have ht : (b*c)^E = (b*c)^(E-1)*(b*c) := by
      conv_lhs => rw [← he,pow_succ]
    rw [ht] at h₁'
    linear_combination h₁'-h₂'
  have hg := (mul_eq_zero.mp hprod).resolve_left
    (mul_ne_zero (pow_ne_zero _ (mul_ne_zero hb hc)) (sub_ne_zero.mpr hbc))
  exact ⟨by simpa [hg] using h₁',hg⟩
