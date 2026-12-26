import ThreeSummands

open SliwaSeventhFacet

/-- The adjacent, axis and wrapped equations kill the normalized trivial-sector residual. -/
theorem SliwaSeventhFacet.trivialResidual_zero {F : Type*} [Field F] [CharZero F]
    (K : ℕ) (hK : 5 ≤ K) (f A B C : ℕ → F)
    (ha : A 0 = 0) (hb : B 0 = 0) (hc : C 0 = 0)
    (hadj : ∀ x y z, x+y+z ≤ K-3 →
      f (x+y+z+1)-f (x+y+z+2) +
        (A x-A (x+1))+(B y-B (y+1))+(C z-C (z+1)) = 0)
    (haxis : ∀ l, 0 < l → l < K →
      (f l-f 0 = A (K-l)-B l-C l) ∧
      (f l-f 0 = B (K-l)-A l-C l) ∧
      (f l-f 0 = C (K-l)-A l-B l))
    (hwrap : f 0-f (K-1)+(A 1-A 0)+(B 2-B 1)+(C (K-2)-C (K-3))=0) :
    (∀ l, l < K → f l = f 0) ∧
      ∀ l, l < K → A l = 0 ∧ B l = 0 ∧ C l = 0 := by
  let dA (x : ℕ) := A (x+1)-A x
  let dB (x : ℕ) := B (x+1)-B x
  let dC (x : ℕ) := C (x+1)-C x
  have hsum (x y z : ℕ) (h : x+y+z ≤ K-3) :
      dA x+dB y+dC z = f (x+y+z+1)-f (x+y+z+2) := by
    dsimp [dA,dB,dC]
    linear_combination -(hadj x y z h)
  obtain ⟨b,hd⟩ := three_summands_affine dA dB dC (fun x => f (x+1)-f (x+2)) (K-3) hsum
  let a := dA 0
  let aB := dB 0
  let aC := dC 0
  have hA (l : ℕ) (hl : l ≤ K-2) : A l = a*(l:F)+b*(l:F)*((l:F)-1)/2 := by
    have h := quadratic_of_affine_difference A a b (K-2)
      (fun x hx => by simpa only [mul_comm (x:F) b] using (hd x (by omega)).1) l hl
    simpa only [ha,zero_add] using h
  have hB (l : ℕ) (hl : l ≤ K-2) : B l = aB*(l:F)+b*(l:F)*((l:F)-1)/2 := by
    have h := quadratic_of_affine_difference B aB b (K-2)
      (fun x hx => by simpa only [mul_comm (x:F) b] using (hd x (by omega)).2.1) l hl
    simpa only [hb,zero_add] using h
  have hC (l : ℕ) (hl : l ≤ K-2) : C l = aC*(l:F)+b*(l:F)*((l:F)-1)/2 := by
    have h := quadratic_of_affine_difference C aC b (K-2)
      (fun x hx => by simpa only [mul_comm (x:F) b] using (hd x (by omega)).2.2) l hl
    simpa only [hc,zero_add] using h
  have hK₀ : (K : F) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
  have hcast : ((K-2 : ℕ):F)=(K:F)-2 := by exact_mod_cast (Nat.cast_sub (by omega : 2 ≤ K) : _)
  have h₂ := haxis 2 (by omega) (by omega)
  rw [hA _ le_rfl,hB _ le_rfl,hC _ le_rfl,hA 2 (by omega),hB 2 (by omega),hC 2 (by omega),hcast] at h₂
  have hAB : aB=a := by
    have he : (K:F)*(aB-a)=0 := by linear_combination h₂.1-h₂.2.1
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hK₀)
  have hAC : aC=a := by
    have he : (K:F)*(aC-a)=0 := by linear_combination h₂.1-h₂.2.2
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hK₀)
  have hhigh := haxis 1 (by omega) (by omega)
  have hab (l : ℕ) (hl : l < K) : B l=A l := by
    by_cases he : l ≤ K-2
    · rw [hB l he,hA l he,hAB]
    · have hl' : l=K-1 := by omega
      subst l
      rw [hA 1 (by omega),hB 1 (by omega),hAB] at hhigh
      linear_combination hhigh.1-hhigh.2.1
  have hac (l : ℕ) (hl : l < K) : C l=A l := by
    by_cases he : l ≤ K-2
    · rw [hC l he,hA l he,hAC]
    · have hl' : l=K-1 := by omega
      subst l
      have hh := haxis 1 (by omega) (by omega)
      rw [hA 1 (by omega),hC 1 (by omega),hAC] at hh
      linear_combination hh.1-hh.2.2
  have hf (l : ℕ) (hl : 0 < l) (hlK : l < K) :
      f l-f 0=A (K-l)-2*A l := by
    have h := (haxis l hl hlK).1
    rw [hab l hlK,hac l hlK] at h
    linear_combination h
  have hdiff (s : ℕ) (hs : 1 ≤ s) (hsK : s+1 < K) :
      f (s+1)-f s= -dA (s-1)-2*a := by
    have hh := hadj (s-1) 0 0 (by omega)
    simp only [Nat.add_zero,Nat.sub_add_cancel hs] at hh
    have he : s-1+2=s+1 := by omega
    rw [he] at hh
    have hb0 : B 1-B 0=a := hAB
    have hc0 : C 1-C 0=a := hAC
    have ha0 : dA (s-1)=A s-A (s-1) := by simp [dA,Nat.sub_add_cancel hs]
    rw [ha0]
    linear_combination -hh-hb0-hc0
  have hf2 := hf 2 (by omega) (by omega)
  have hf3 := hf 3 (by omega) (by omega)
  have hd2 := hdiff 2 (by omega) (by omega)
  have h1 := (hd 1 (by omega)).1
  have h2 := (hd 2 (by omega)).1
  have h3 := (hd (K-3) le_rfl).1
  have he : K-3+1=K-2 := by omega
  change A (K-3+1)-A (K-3)=a+((K-3:ℕ):F)*b at h3
  rw [he] at h3
  have hcast3 : ((K-3:ℕ):F)=(K:F)-3 := by rw [Nat.cast_sub (by omega : 3 ≤ K)]; norm_num
  rw [hcast3] at h3
  have hbzero : b=0 := by
    have he' : (K:F)*b=0 := by
      change A 2-A 1=a+(1:ℕ)*b at h1
      change A 3-A 2=a+(2:ℕ)*b at h2
      change f 3-f 2= -(A 2-A 1)-2*a at hd2
      norm_num at h1 h2
      linear_combination hf3-hf2-hd2-h3-2*h2+h1
    exact (mul_eq_zero.mp he').resolve_left hK₀
  have hlin (l : ℕ) (hl : l ≤ K-2) : A l=a*(l:F) := by
    rw [hA l hl,hbzero]; ring
  have hlast : A (K-1)=a*((K-1:ℕ):F) := by
    have h₁ := hf 1 (by omega) (by omega)
    have h₂' := hf 2 (by omega) (by omega)
    have hΔ := hdiff 1 (by omega) (by omega)
    change f 2-f 1= -a-2*a at hΔ
    rw [hlin 1 (by omega)] at h₁
    rw [hlin _ le_rfl,hlin 2 (by omega),hcast] at h₂'
    rw [Nat.cast_sub (by omega : 1 ≤ K)]
    push_cast
    linear_combination -h₁+h₂'-hΔ
  have hlin' (l : ℕ) (hl : l < K) : A l=a*(l:F) := by
    by_cases he : l ≤ K-2
    · exact hlin l he
    · have : l=K-1 := by omega
      rwa [this]
  have hazero : a=0 := by
    have hh := hf (K-1) (by omega) (by omega)
    have he' : K-(K-1)=1 := by omega
    rw [he',hlin' 1 (by omega),hlin' _ (by omega)] at hh
    rw [hab 2 (by omega),hab 1 (by omega),hac (K-2) (by omega),hac (K-3) (by omega),
      hlin' 1 (by omega),hlin' 2 (by omega),hlin' (K-2) (by omega),
      hlin' (K-3) (by omega),ha,hcast,hcast3] at hwrap
    rw [Nat.cast_sub (by omega : 1 ≤ K)] at hh
    push_cast at hh
    have hh' : (K:F)*a=0 := by linear_combination (hwrap+hh)/2
    exact (mul_eq_zero.mp hh').resolve_left hK₀
  have hh (l : ℕ) (hl : l < K) : A l=0 := by simp [hlin' l hl,hazero]
  refine ⟨?_,fun l hl => ⟨hh l hl,(hab l hl).trans (hh l hl),(hac l hl).trans (hh l hl)⟩⟩
  intro l hl
  by_cases hz : l=0
  · simp [hz]
  · have he := hf l (by omega) hl
    rw [hh l hl,hh (K-l) (by omega)] at he
    linear_combination he
