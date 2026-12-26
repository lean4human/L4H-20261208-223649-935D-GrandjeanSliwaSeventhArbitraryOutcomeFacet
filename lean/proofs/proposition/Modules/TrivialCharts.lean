import TrivialFourierForm

open SliwaSeventhFacet

theorem SliwaSeventhFacet.axis_stratum_realized {K : ℕ} [NeZero K] (t : ℤ)
    (ht : 0 < t ∧ t < K) (d : ℤ × ℤ × ℤ) (hd : onAxis t d) :
    ∃ a : Saturator K, baseSum a.val = 0 ∧ otherSum a.val = t ∧ partySums a.val = d := by
  have hK : 0 < (K : ℤ) := by omega
  have h₁ : 0 ≤ d.1 ∧ d.1 < K := by
    rcases hd with rfl | rfl | rfl <;> simp [ht,ht.1.le,show 0 < K by omega]
  have h₂ : 0 ≤ d.2.1 ∧ d.2.1 < K := by
    rcases hd with rfl | rfl | rfl <;> simp [ht,ht.1.le,show 0 < K by omega]
  have h₃ : 0 ≤ d.2.2 ∧ d.2.2 < K := by
    rcases hd with rfl | rfl | rfl <;> simp [ht,ht.1.le,show 0 < K by omega]
  have he : tripleTotal d = 0+t := by
    rcases hd with rfl | rfl | rfl <;> simp [tripleTotal]
  obtain ⟨a,ha,hb,hc⟩ := residue_orbit_realized 0 t d ⟨le_rfl,hK⟩ ⟨ht.1.le,ht.2⟩
    h₁ h₂ h₃ (he ▸ Int.ModEq.refl _)
  refine ⟨⟨a,?_⟩,ha,hb,hc⟩
  rw [ha,hb,hc]
  exact Or.inr (Or.inl ⟨rfl,ht.1,Or.inl hd⟩)

theorem SliwaSeventhFacet.adjacent_stratum_realized {K : ℕ} [NeZero K] (s : ℤ)
    (hs : 1 ≤ s ∧ s+1 < K) (e : ℤ × ℤ × ℤ)
    (he₀ : 0 ≤ e.1 ∧ 0 ≤ e.2.1 ∧ 0 ≤ e.2.2) (he : tripleTotal e = s-1) :
    ∃ a : Saturator K, baseSum a.val = s ∧ otherSum a.val = s+1 ∧
      partySums a.val = (s-e.1,s-e.2.1,s-e.2.2) := by
  let d : ℤ × ℤ × ℤ := (s-e.1,s-e.2.1,s-e.2.2)
  have hs' : e.1+e.2.1+e.2.2=s-1 := he
  have hh (x y z : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (h : x+y+z = s-1) :
      0 ≤ s-x ∧ s-x < K := by omega
  have hd : tripleTotal d = s+(s+1) := by
    change (s-e.1)+(s-e.2.1)+(s-e.2.2)=s+(s+1)
    omega
  obtain ⟨a,ha,hb,hc⟩ := residue_orbit_realized s (s+1) d ⟨by omega,by omega⟩ ⟨by omega,hs.2⟩
    (hh e.1 e.2.1 e.2.2 he₀.1 he₀.2.1 he₀.2.2 hs')
    (hh e.2.1 e.1 e.2.2 he₀.2.1 he₀.1 he₀.2.2 (by omega))
    (hh e.2.2 e.1 e.2.1 he₀.2.2 he₀.1 he₀.2.1 (by omega))
    (hd ▸ Int.ModEq.refl _)
  refine ⟨⟨a,?_⟩,ha,hb,hc⟩
  rw [ha,hb,hc]
  exact Or.inl ⟨by omega,by omega,by simpa [inBox,d,min_eq_left (show s ≤ s+1 by omega)] using he₀,hd⟩

theorem SliwaSeventhFacet.wrapped_stratum_realized {K : ℕ} [NeZero K] (t : ℤ)
    (ht : 0 < t ∧ t < K) (d : ℤ × ℤ × ℤ) (hbox : inBox t d)
    (h₁ : 0 ≤ d.1) (h₂ : 0 ≤ d.2.1) (h₃ : 0 ≤ d.2.2)
    (he : tripleTotal d = t+(K : ℤ)) :
    ∃ a : Saturator K, baseSum a.val = 0 ∧ otherSum a.val = t ∧ partySums a.val = d := by
  have hK : 0 < (K : ℤ) := by omega
  have he' : tripleTotal d ≡ 0+t [ZMOD (K : ℤ)] := by
    rw [he,zero_add]
    exact Int.modEq_iff_dvd.mpr ⟨-1,by ring⟩
  obtain ⟨a,ha,hb,hc⟩ := residue_orbit_realized 0 t d ⟨le_rfl,hK⟩ ⟨ht.1.le,ht.2⟩
    ⟨h₁,hbox.1.trans_lt ht.2⟩ ⟨h₂,hbox.2.1.trans_lt ht.2⟩ ⟨h₃,hbox.2.2.trans_lt ht.2⟩ he'
  refine ⟨⟨a,?_⟩,ha,hb,hc⟩
  rw [ha,hb,hc]
  exact Or.inr (Or.inl ⟨rfl,ht.1,Or.inr ⟨hbox,he⟩⟩)

theorem SliwaSeventhFacet.trivial_boundary_stratum {K : ℕ} [NeZero K] (hK : 5 ≤ K) :
    ∃ a : Saturator K, baseSum a.val = 0 ∧ otherSum a.val = (K : ℤ)-1 ∧
      partySums a.val = ((K : ℤ)-1,(K : ℤ)-2,2) := by
  apply wrapped_stratum_realized ((K : ℤ)-1) (by omega) ((K : ℤ)-1,(K : ℤ)-2,2)
  · change (K:ℤ)-1 ≤ (K:ℤ)-1 ∧ (K:ℤ)-2 ≤ (K:ℤ)-1 ∧ 2 ≤ (K:ℤ)-1
    omega
  · change 0 ≤ (K:ℤ)-1; omega
  · change 0 ≤ (K:ℤ)-2; omega
  · norm_num
  · unfold tripleTotal
    ring
