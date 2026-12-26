import CubicInterpolation

open scoped BigOperators
open SliwaSeventhFacet

private theorem roots3_injective {F : Type*} (a b c : F)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Function.Injective (![a,b,c] : Fin 3 → F) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp_all [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]

theorem SliwaSeventhFacet.distinctChart_diagonal_exponentials {F : Type*} [Field F]
    (a b c : F) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (f g A B C P Q R : ℕ → F) (N : ℕ)
    (hz : ∀ e, chartSum e ≤ N → distinctChart a b c f g A B C P Q R e = 0) :
    ∃ α β : Fin 3 → F, ∀ i, 1 ≤ i → i ≤ N →
      f i = ∑ j, α j*(![a,b,c] j)^i ∧
      g i = ∑ j, β j*(![a⁻¹,b⁻¹,c⁻¹] j)^i := by
  have hrec (i : ℕ) (hi : 1 ≤ i) (hN : i+3≤N) :=
    distinctChart_diagonal_recurrences a b c hb hc hab f g A B C P Q R N hz i hi hN
  let r : Fin 3 → F := ![a,b,c]
  have hr : Function.Injective r := roots3_injective a b c hab hac hbc
  have hr₀ (j : Fin 3) : r j ≠ 0 := by fin_cases j <;> simpa [r]
  have hroot (j : Fin 3) : (1*r j-b)*(1*r j-c)*(1*r j-a)=0 := by
    fin_cases j <;> simp [r]
  obtain ⟨α,hα⟩ := cubic_interpolation r hr hr₀ b c a 1 1 1
    (by simp) hroot f 1 N (fun i hi hN => (hrec i hi hN).1)
  let s : Fin 3 → F := ![a⁻¹,b⁻¹,c⁻¹]
  have hs : Function.Injective s := roots3_injective _ _ _
    (fun h => hab (inv_injective h)) (fun h => hac (inv_injective h)) (fun h => hbc (inv_injective h))
  have hs₀ (j : Fin 3) : s j ≠ 0 := by fin_cases j <;> simp [s,ha,hb,hc]
  have hroot' (j : Fin 3) : ((b*c)*s j-b)*((a*c)*s j-c)*((a*b)*s j-a)=0 := by
    have e₁ : a*c*a⁻¹=c := by field_simp
    have e₂ : a*b*b⁻¹=a := by field_simp
    have e₃ : b*c*c⁻¹=b := by field_simp
    fin_cases j <;> simp [s,e₁,e₂,e₃]
  obtain ⟨β,hβ⟩ := cubic_interpolation s hs hs₀ b c a (b*c) (a*c) (a*b)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero hb hc) (mul_ne_zero ha hc)) (mul_ne_zero ha hb))
    hroot' g 1 N (fun i hi hN => (hrec i hi hN).2)
  exact ⟨α,β,fun i hi hN => ⟨hα i hi hN,hβ i hi hN⟩⟩
