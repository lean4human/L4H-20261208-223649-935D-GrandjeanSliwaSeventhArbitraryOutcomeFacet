import DistinctSector

open scoped BigOperators
open SliwaSeventhFacet

theorem SliwaSeventhFacet.repeated_chart {F : Type*} [CommRing F] (y : F)
    (f g A B C P Q R : ℕ → F) (e : Triple ℕ) :
    distinctChart y 1 1 f g A B C P Q R e =
      f (chartSum e)+y^(e.2.1+e.2.2)*g (chartSum e)+
      (y^(e.2.1+e.2.2)*A e.1+B e.2.1+C e.2.2)+
      (P e.1+y^e.2.2*Q e.2.1+y^e.2.1*R e.2.2) := by
  simp only [distinctChart,pow_add,one_pow,one_mul,mul_one]

theorem SliwaSeventhFacet.repeated_diagonal_recurrences {F : Type*} [Field F]
    (y : F) (hy : y≠1) (f g A B C P Q R : ℕ → F) (N : ℕ)
    (hz : ∀ e, chartSum e ≤ N → distinctChart y 1 1 f g A B C P Q R e=0)
    (i : ℕ) (hi : 1 ≤ i) (hn : i+3≤N) :
    diagonalCubic y 1 1 f i=0 ∧ twistedCubic y 1 1 g i=0 :=
  distinctChart_diagonal_recurrences y 1 1 one_ne_zero one_ne_zero hy
    f g A B C P Q R N hz i hi hn

theorem SliwaSeventhFacet.confluent_interpolation {F : Type*} [Field F]
    (y : F) (hy : y≠0) (hy₁ : y≠1) (f : ℕ → F) (N : ℕ)
    (hf : ∀ i, 1 ≤ i → i+3≤N → diagonalCubic y 1 1 f i=0) :
    ∃ a b c : F, ∀ i, 1 ≤ i → i≤N → f i=a+b*i+c*y^i := by
  let c := (f 3-2*f 2+f 1)/(y*(y-1)^2)
  let b := f 2-f 1-c*(y^2-y)
  let a := f 1-b-c*y
  let g (i : ℕ) := a+b*i+c*y^i
  have hc : c*(y*(y-1)^2)=f 3-2*f 2+f 1 :=
    div_mul_cancel₀ _ (mul_ne_zero hy (pow_ne_zero _ (sub_ne_zero.mpr hy₁)))
  have h₁ : f 1=g 1 := by simp only [g,a,Nat.cast_one,pow_one]; ring
  have h₂ : f 2=g 2 := by simp only [g,a,b,Nat.cast_ofNat]; ring
  have h₃ : f 3=g 3 := by
    simp only [g,a,b,Nat.cast_ofNat]
    linear_combination -hc
  have hrec (G : ℕ → F) (i : ℕ) :
      diagonalCubic y 1 1 G i =
        G (i+3)-(y+2)*G (i+2)+(2*y+1)*G (i+1)-y*G i := by
    unfold diagonalCubic
    rw [weightedCubic_expand]
    ring
  have hg (i : ℕ) : diagonalCubic y 1 1 g i=0 := by
    rw [hrec]
    simp only [g,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,pow_add,pow_one]
    ring
  refine ⟨a,b,c,?_⟩
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi hN
    by_cases hlt : i≤3
    · interval_cases i <;> assumption
    · have hs : i-3+3=i := by omega
      have hF := hf (i-3) (by omega) (by omega)
      have hG := hg (i-3)
      rw [hrec,hs,ih (i-3) (by omega) (by omega) (by omega),
        ih (i-3+1) (by omega) (by omega) (by omega),
        ih (i-3+2) (by omega) (by omega) (by omega)] at hF
      rw [hrec,hs] at hG
      linear_combination hF-hG

theorem SliwaSeventhFacet.twisted_confluent {F : Type*} [Field F]
    (y : F) (hy : y≠0) (hy₁ : y≠1) (g : ℕ → F) (N : ℕ)
    (hg : ∀ i, 1 ≤ i → i+3≤N → twistedCubic y 1 1 g i=0) :
    ∃ a b c : F, ∀ i, 1 ≤ i → i≤N → g i=a+b*i+c*(y⁻¹)^i := by
  have h (i : ℕ) : twistedCubic y 1 1 g i = y^2*diagonalCubic y⁻¹ 1 1 g i := by
    unfold twistedCubic diagonalCubic
    rw [weightedCubic_expand,weightedCubic_expand]
    field_simp [hy]
    ring
  have he : y⁻¹≠1 := by
    intro ht
    exact hy₁ (inv_injective (by simpa using ht))
  apply confluent_interpolation y⁻¹ (inv_ne_zero hy) he g N
  intro i hi hn
  have hz := hg i hi hn
  rw [h] at hz
  exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hy)
