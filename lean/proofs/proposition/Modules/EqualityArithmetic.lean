import SlackIdentity

open SliwaSeventhFacet

def SliwaSeventhFacet.inBox (s : ℤ) (d : ℤ × ℤ × ℤ) : Prop :=
  d.1 ≤ s ∧ d.2.1 ≤ s ∧ d.2.2 ≤ s

def SliwaSeventhFacet.onAxis (t : ℤ) (d : ℤ × ℤ × ℤ) : Prop :=
  d = (t,0,0) ∨ d = (0,t,0) ∨ d = (0,0,t)

def SliwaSeventhFacet.saturationStratum (M s t : ℤ) (d : ℤ × ℤ × ℤ) : Prop :=
  (0 < s ∧ 0 < t ∧ inBox (min s t) d ∧ tripleTotal d = s+t) ∨
  (s = 0 ∧ 0 < t ∧ (onAxis t d ∨ (inBox t d ∧ tripleTotal d = t+M))) ∨
  (s = 0 ∧ t = 0 ∧ d = (0,0,0))

theorem SliwaSeventhFacet.winding_bounds (M s t j : ℤ) (d : ℤ × ℤ × ℤ)
    (hM : 0 < M) (hs : 0 ≤ s ∧ s < M) (ht : 0 ≤ t ∧ t < M)
    (h₁ : 0 ≤ d.1 ∧ d.1 < M) (h₂ : 0 ≤ d.2.1 ∧ d.2.1 < M) (h₃ : 0 ≤ d.2.2 ∧ d.2.2 < M)
    (he : tripleTotal d = s+t+M*j) :
    -1 ≤ j ∧ j ≤ 2 := by
  have hlo : -(2*M) < M*j := by unfold tripleTotal at he; omega
  have hhi : M*j < 3*M := by unfold tripleTotal at he; omega
  have ha : -2 < j := lt_of_mul_lt_mul_left (by linarith only [hlo] : M*(-2) < M*j) hM.le
  have hb : j < 3 := lt_of_mul_lt_mul_left (by linarith only [hhi] : M*j < M*3) hM.le
  omega

private theorem comparisons_nonneg (s : ℤ) (d : ℤ × ℤ × ℤ) : 0 ≤ comparisons s d := by
  unfold comparisons
  positivity

private theorem comparisons_zero (s : ℤ) (d : ℤ × ℤ × ℤ) :
    comparisons s d = 0 ↔ inBox s d := by
  unfold comparisons inBox
  split <;> split <;> split <;> omega

private theorem positive_pair_large_winding (M s t : ℤ) (d : ℤ × ℤ × ℤ)
    (hs₀ : 0 ≤ s) (hs : s < M) (hst : s ≤ t)
    (h₁ : d.1 < M) (h₂ : d.2.1 < M) (h₃ : d.2.2 < M)
    (j : ℤ) (hj : j = 1 ∨ j = 2) (he : tripleTotal d = s+t+M*j) :
    2*j < comparisons s d+comparisons t d := by
  unfold comparisons tripleTotal at *
  rcases hj with rfl | rfl <;> simp only [mul_one, mul_two] at * <;>
    split <;> split <;> split <;> split <;> split <;> split <;> omega

private theorem positive_pair (M s t j : ℤ) (d : ℤ × ℤ × ℤ)
    (hM : 0 < M) (hs : 0 < s ∧ s < M) (ht : 0 < t ∧ t < M)
    (h₁ : 0 ≤ d.1 ∧ d.1 < M) (h₂ : 0 ≤ d.2.1 ∧ d.2.1 < M) (h₃ : 0 ≤ d.2.2 ∧ d.2.2 < M)
    (he : tripleTotal d = s+t+M*j) :
    0 ≤ comparisons s d+comparisons t d-2*j ∧
      (comparisons s d+comparisons t d-2*j = 0 ↔ inBox (min s t) d ∧ tripleTotal d = s+t) := by
  have hb := winding_bounds M s t j d hM ⟨hs.1.le,hs.2⟩ ⟨ht.1.le,ht.2⟩ h₁ h₂ h₃ he
  have h := comparisons_nonneg s d
  have h' := comparisons_nonneg t d
  by_cases hJ : j = 0
  · subst j
    rw [mul_zero,sub_zero,add_zero] at *
    refine ⟨by omega,?_⟩
    rw [show comparisons s d+comparisons t d = 0 ↔ comparisons s d = 0 ∧ comparisons t d = 0 by omega,
      comparisons_zero,comparisons_zero]
    unfold inBox
    simp only [he,le_min_iff,and_true]
    tauto
  · have hpos : 0 < comparisons s d+comparisons t d-2*j := by
      by_cases hj : j < 0
      · omega
      have hj' : j = 1 ∨ j = 2 := by omega
      rcases le_total s t with hst | hts
      · have hineq := positive_pair_large_winding M s t d hs.1.le hs.2 hst h₁.2 h₂.2 h₃.2 j hj' he
        omega
      · have hswap : tripleTotal d = t+s+M*j := by linarith only [he]
        have hineq := positive_pair_large_winding M t s d ht.1.le ht.2 hts h₁.2 h₂.2 h₃.2 j hj' hswap
        omega
    refine ⟨hpos.le,iff_of_false hpos.ne' ?_⟩
    rintro ⟨_, hsum⟩
    apply hJ
    have hz : M*j = 0 := by linarith only [he,hsum]
    exact (mul_eq_zero.mp hz).resolve_left hM.ne'

private theorem zero_left (M t j : ℤ) (d : ℤ × ℤ × ℤ)
    (hM : 0 < M) (ht : 0 < t ∧ t < M)
    (h₁ : 0 ≤ d.1 ∧ d.1 < M) (h₂ : 0 ≤ d.2.1 ∧ d.2.1 < M) (h₃ : 0 ≤ d.2.2 ∧ d.2.2 < M)
    (he : tripleTotal d = t+M*j) :
    0 ≤ comparisons 0 d+comparisons t d-2*j-1 ∧
      (comparisons 0 d+comparisons t d-2*j-1 = 0 ↔ onAxis t d ∨ (inBox t d ∧ tripleTotal d = t+M)) := by
  have hb := winding_bounds M 0 t j d hM ⟨le_rfl,hM⟩ ⟨ht.1.le,ht.2⟩ h₁ h₂ h₃ (by simpa using he)
  have hj : 0 ≤ j := by
    by_contra! hh
    have hh' : j = -1 := by omega
    rw [hh',mul_neg_one] at he
    unfold tripleTotal at he
    omega
  have hcases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases d with ⟨x,y,z⟩
  unfold comparisons onAxis inBox tripleTotal at *
  simp only [Prod.mk.injEq] at *
  rcases hcases with rfl | rfl | rfl <;> simp only [mul_zero,mul_one,mul_two,add_zero,sub_zero] at * <;>
      split <;> split <;> split <;> split <;> split <;> split <;> omega

private theorem zero_pair (M j : ℤ) (d : ℤ × ℤ × ℤ)
    (hM : 0 < M)
    (h₁ : 0 ≤ d.1 ∧ d.1 < M) (h₂ : 0 ≤ d.2.1 ∧ d.2.1 < M) (h₃ : 0 ≤ d.2.2 ∧ d.2.2 < M)
    (he : tripleTotal d = M*j) :
    0 ≤ comparisons 0 d+comparisons 0 d-2*j ∧
      (comparisons 0 d+comparisons 0 d-2*j = 0 ↔ d = (0,0,0)) := by
  have hb := winding_bounds M 0 0 j d hM ⟨le_rfl,hM⟩ ⟨le_rfl,hM⟩ h₁ h₂ h₃ (by simpa using he)
  have hcases : j = -1 ∨ j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases d with ⟨x,y,z⟩
  unfold comparisons tripleTotal at *
  simp only [Prod.mk.injEq] at *
  rcases hcases with rfl | rfl | rfl | rfl <;>
    simp only [mul_neg_one,mul_zero,mul_one,mul_two,sub_zero] at * <;>
    split <;> split <;> split <;> omega

theorem SliwaSeventhFacet.integralSlack_nonneg_and_eq (M s t j : ℤ) (d : ℤ × ℤ × ℤ)
    (hM : 0 < M) (hs : 0 ≤ s ∧ s < M) (ht : 0 ≤ t ∧ t < M)
    (h₁ : 0 ≤ d.1 ∧ d.1 < M) (h₂ : 0 ≤ d.2.1 ∧ d.2.1 < M) (h₃ : 0 ≤ d.2.2 ∧ d.2.2 < M)
    (he : tripleTotal d = s+t+M*j) :
    0 ≤ integralSlack s t j d ∧ (integralSlack s t j d = 0 ↔ saturationStratum M s t d) := by
  rcases eq_or_lt_of_le hs.1 with hS | hS <;>
    rcases eq_or_lt_of_le ht.1 with hT | hT
  · subst s t
    simpa [integralSlack,saturationStratum] using zero_pair M j d hM h₁ h₂ h₃ (by simpa using he)
  · subst s
    simpa [integralSlack,saturationStratum,hT,hT.ne'] using
      zero_left M t j d hM ⟨hT,ht.2⟩ h₁ h₂ h₃ (by simpa using he)
  · subst t
    have hh := (zero_left M s j d hM ⟨hS,hs.2⟩ h₁ h₂ h₃ (by simpa using he)).1
    have hp : 0 < integralSlack s 0 j d := by
      simp only [integralSlack,hS.ne',ite_false,ite_true,sub_zero]
      omega
    exact ⟨hp.le,iff_of_false hp.ne' (by simp [saturationStratum,hS.ne'])⟩
  · simpa [integralSlack,saturationStratum,hS,hT,hS.ne',hT.ne'] using
      positive_pair M s t j d hM ⟨hS,hs.2⟩ ⟨hT,ht.2⟩ h₁ h₂ h₃ he
