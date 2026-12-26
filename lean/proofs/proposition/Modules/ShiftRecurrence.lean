import InvariantEvaluation

open SliwaSeventhFacet

def SliwaSeventhFacet.shiftFilter {F : Type*} [Ring F] {X : Type*}
    (T : X → X) (r : F) (f : X → F) (x : X) : F :=
  f (T x)-r*f x

theorem SliwaSeventhFacet.shiftFilter_combine {F : Type*} [CommRing F] {X : Type*}
    (T : X → X) (r : F) (f g : X → F) :
    shiftFilter T r (f+g) = shiftFilter T r f+shiftFilter T r g := by
  funext x
  simp only [shiftFilter,Pi.add_apply]
  ring

theorem SliwaSeventhFacet.shiftFilter_commute {F : Type*} [CommRing F] {X : Type*}
    (T U : X → X) (h : Function.Commute T U) (r s : F) (f : X → F) :
    shiftFilter T r (shiftFilter U s f) = shiftFilter U s (shiftFilter T r f) := by
  funext x
  simp only [shiftFilter,h.eq x]
  ring

theorem SliwaSeventhFacet.shiftFilter_eigen {F : Type*} [Ring F] {X : Type*}
    (T : X → X) (r : F) (f : X → F) (h : ∀ x, f (T x)=r*f x) :
    shiftFilter T r f = 0 := by
  funext x
  simp [shiftFilter,h]

def SliwaSeventhFacet.stepX (e : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (e.1+1,e.2.1,e.2.2)
def SliwaSeventhFacet.stepY (e : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (e.1,e.2.1+1,e.2.2)
def SliwaSeventhFacet.stepZ (e : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (e.1,e.2.1,e.2.2+1)

def SliwaSeventhFacet.chartSum (e : ℕ × ℕ × ℕ) : ℕ := e.1+e.2.1+e.2.2

def SliwaSeventhFacet.chartCubic {F : Type*} [Ring F] (a b c : F)
    (f : ℕ × ℕ × ℕ → F) : ℕ × ℕ × ℕ → F :=
  shiftFilter stepX b (shiftFilter stepY c (shiftFilter stepZ a f))

theorem SliwaSeventhFacet.chartCubic_zero {F : Type*} [Ring F] (a b c : F)
    (f : ℕ × ℕ × ℕ → F) (N : ℕ)
    (hf : ∀ e, chartSum e ≤ N → f e=0) (e : ℕ × ℕ × ℕ) (he : chartSum e+3≤N) :
    chartCubic a b c f e=0 := by
  have hx (p : ℕ × ℕ × ℕ) : chartSum (stepX p)=chartSum p+1 := by
    simp only [chartSum,stepX]
    omega
  have hy (p : ℕ × ℕ × ℕ) : chartSum (stepY p)=chartSum p+1 := by
    simp only [chartSum,stepY]
    omega
  have hz (p : ℕ × ℕ × ℕ) : chartSum (stepZ p)=chartSum p+1 := by
    simp only [chartSum,stepZ]
    omega
  unfold chartCubic shiftFilter
  have hh (p : ℕ × ℕ × ℕ) (hp : chartSum p+2≤N) :
      f (stepZ (stepY p))=0 ∧ f (stepY p)=0 ∧ f (stepZ p)=0 ∧ f p=0 :=
    ⟨hf _ (by rw [hz,hy]; omega),hf _ (by rw [hy]; omega),
      hf _ (by rw [hz]; omega),hf _ (by omega)⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hh (stepX e) (by rw [hx]; omega)
  obtain ⟨h₅,h₆,h₇,h₈⟩ := hh e (by omega)
  simp only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,mul_zero,sub_zero]

theorem SliwaSeventhFacet.chartCubic_axis_X {F : Type*} [CommRing F] (a b c r s : F)
    (f : ℕ → F) (h : s=a ∨ r=c) :
    chartCubic a b c (fun e => r^e.2.1*s^e.2.2*f e.1)=0 := by
  have hY : ∀ e : ℕ × ℕ × ℕ,
      r^(stepY e).2.1*s^(stepY e).2.2*f (stepY e).1 = r*(r^e.2.1*s^e.2.2*f e.1) := by
    intro e
    unfold stepY
    simp only [pow_succ]
    ring
  have hZ : ∀ e : ℕ × ℕ × ℕ,
      r^(stepZ e).2.1*s^(stepZ e).2.2*f (stepZ e).1 = s*(r^e.2.1*s^e.2.2*f e.1) := by
    intro e
    unfold stepZ
    simp only [pow_succ]
    ring
  rcases h with rfl | rfl
  · unfold chartCubic
    rw [shiftFilter_eigen stepZ _ _ hZ]
    funext e
    simp [shiftFilter]
  · unfold chartCubic
    rw [shiftFilter_commute stepY stepZ (fun _ => rfl),shiftFilter_eigen stepY _ _ hY]
    funext e
    simp [shiftFilter]

theorem SliwaSeventhFacet.chartCubic_axis_Y {F : Type*} [CommRing F] (a b c r s : F)
    (f : ℕ → F) (h : s=a ∨ r=b) :
    chartCubic a b c (fun e => r^e.1*s^e.2.2*f e.2.1)=0 := by
  have hX : ∀ e : ℕ × ℕ × ℕ,
      r^(stepX e).1*s^(stepX e).2.2*f (stepX e).2.1 = r*(r^e.1*s^e.2.2*f e.2.1) := by
    intro e
    unfold stepX
    simp only [pow_succ]
    ring
  have hZ : ∀ e : ℕ × ℕ × ℕ,
      r^(stepZ e).1*s^(stepZ e).2.2*f (stepZ e).2.1 = s*(r^e.1*s^e.2.2*f e.2.1) := by
    intro e
    unfold stepZ
    simp only [pow_succ]
    ring
  rcases h with rfl | rfl
  · unfold chartCubic
    rw [shiftFilter_eigen stepZ _ _ hZ]
    funext e
    simp [shiftFilter]
  · unfold chartCubic
    rw [shiftFilter_commute stepX stepY (fun _ => rfl),shiftFilter_commute stepX stepZ (fun _ => rfl),
      shiftFilter_eigen stepX _ _ hX]
    funext e
    simp [shiftFilter]

theorem SliwaSeventhFacet.chartCubic_axis_Z {F : Type*} [CommRing F] (a b c r s : F)
    (f : ℕ → F) (h : s=c ∨ r=b) :
    chartCubic a b c (fun e => r^e.1*s^e.2.1*f e.2.2)=0 := by
  have hX : ∀ e : ℕ × ℕ × ℕ,
      r^(stepX e).1*s^(stepX e).2.1*f (stepX e).2.2 = r*(r^e.1*s^e.2.1*f e.2.2) := by
    intro e
    unfold stepX
    simp only [pow_succ]
    ring
  have hY : ∀ e : ℕ × ℕ × ℕ,
      r^(stepY e).1*s^(stepY e).2.1*f (stepY e).2.2 = s*(r^e.1*s^e.2.1*f e.2.2) := by
    intro e
    unfold stepY
    simp only [pow_succ]
    ring
  rcases h with rfl | rfl
  · unfold chartCubic
    rw [shiftFilter_commute stepY stepZ (fun _ => rfl),shiftFilter_eigen stepY _ _ hY]
    funext e
    simp [shiftFilter]
  · unfold chartCubic
    rw [shiftFilter_commute stepX stepY (fun _ => rfl),shiftFilter_commute stepX stepZ (fun _ => rfl),
      shiftFilter_eigen stepX _ _ hX]
    funext e
    simp [shiftFilter]
