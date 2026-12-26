import RepeatedJets

open SliwaSeventhFacet

abbrev SliwaSeventhFacet.ZeroOnDiagonal {K : ℕ} [NeZero K]
    (q : Triple (ZMod K)) (F : SectorSeq K) : Prop :=
  ∀ e : Triple ℕ, chartSum e<K →
    distinctChart (cyclicChar q.1 1) (cyclicChar q.2.1 1) (cyclicChar q.2.2 1)
      (fun x => F.f x) (fun x => F.g x) (fun x => F.A x) (fun x => F.B x)
      (fun x => F.C x) (fun x => F.P x) (fun x => F.Q x) (fun x => F.R x) e=0

theorem SliwaSeventhFacet.chartZero_of_same {K : ℕ} [NeZero K] {q : Triple (ZMod K)}
    {F G : SectorSeq K} (h : SectorSame q F G) (hz : ZeroOnDiagonal q G) :
    ZeroOnDiagonal q F := by
  intro e he
  rw [← sectorOrbit_on_diagonal, h, sectorOrbit_on_diagonal]
  · exact hz e he
  · simp only [chartSum,Nat.cast_add]
    ring

theorem SliwaSeventhFacet.repeated_normal_diagonal {K : ℕ} [NeZero K]
    (q : ZMod K) (hq : q≠0) (F : SectorSeq K)
    (hz : VanishesOnSaturators (q,0,0) F) :
    ∃ b c : ℂ, ∃ G : SectorSeq K,
      SectorSame (q,0,0) G (subRepeatedJets q F b c) ∧
      ZeroOnDiagonal (q,0,0) G ∧ (∀ x ≠ 0, G.f x=0 ∧ G.g x=0) := by
  let y := cyclicChar q 1
  have chz (x : ZMod K) : cyclicChar 0 x=1 := by simp [cyclicChar]
  have hy : y≠0 := cyclicChar_ne_zero _ _
  have hy₁ : y≠1 := by
    intro h
    apply hq
    apply ZMod.injective_stdAddChar
    have he : cyclicChar q 1=cyclicChar (0:ZMod K) 1 := by rw [chz]; exact h
    simpa [cyclicChar] using he
  have hdiag (e : Triple ℕ) (he : chartSum e ≤ K-1) :
      distinctChart y 1 1 (fun x => F.f x) (fun x => F.g x) (fun x => F.A x) (fun x => F.B x)
        (fun x => F.C x) (fun x => F.P x) (fun x => F.Q x) (fun x => F.R x) e=0 := by
    have h := sectorOrbit_diagonal_zero (q,0,0) F hz e (by have := NeZero.ne K; omega)
    simpa only [chz,y] using h
  have hrec (i : ℕ) (hi : 1 ≤ i) (hn : i+3≤K-1) :=
    repeated_diagonal_recurrences y hy₁ _ _ _ _ _ _ _ _ (K-1) hdiag i hi hn
  obtain ⟨a,b,c,hf⟩ := confluent_interpolation y hy hy₁ (fun x => F.f x) (K-1)
    (fun i hi hn => (hrec i hi hn).1)
  obtain ⟨a',b',c',hg⟩ := twisted_confluent y hy hy₁ (fun x => F.g x) (K-1)
    (fun i hi hn => (hrec i hi hn).2)
  let J := subRepeatedJets q F b b'
  let α : Fin 3 → ℂ := ![c,a,0]
  let β : Fin 3 → ℂ := ![c',a',0]
  let G := moveDiagonalModes (q,0,0) J α β
  have hGJ : SectorSame (q,0,0) G J := fun s t d _ => moveDiagonalModes_value _ _ _ _ s t d
  have hJ : ZeroOnDiagonal (q,0,0) J := by
    intro e he
    simp only [chz]
    rw [repeatedJets_diagonal q F b b' e he]
    exact hdiag e (by omega)
  refine ⟨b,b',G,hGJ,chartZero_of_same hGJ hJ,?_⟩
  intro x hx
  have hPos : 1 ≤ x.val := by
    have hNeg : x.val≠0 := fun he => hx ((val_zero_iff _).mp he)
    omega
  have hK := ZMod.val_lt x
  have h₁ := hf x.val hPos (by omega)
  have h₂ := hg x.val hPos (by omega)
  rw [ZMod.natCast_zmod_val] at h₁ h₂
  have hinv : cyclicChar (-q) 1=y⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    simp only [y,cyclicChar,mul_one,← AddChar.map_add_eq_mul,neg_add_cancel,AddChar.map_zero_eq_one]
  have hα : α 2=0 := rfl
  have hβ : β 2=0 := rfl
  simp only [hα,hβ,G,J,moveDiagonalModes,subRepeatedJets,frequencyExp,show α 0=c from rfl,show α 1=a from rfl,
    show β 0=c' from rfl,show β 1=a' from rfl,neg_zero,chz,mul_one,zero_mul,add_zero,
    cyclicChar_at_val q x,cyclicChar_at_val (-q) x,hinv,h₁,h₂]
  exact ⟨by unfold y; ring,by ring⟩
