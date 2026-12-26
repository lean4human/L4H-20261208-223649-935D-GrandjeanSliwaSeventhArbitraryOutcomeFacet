import NontrivialSector

open scoped BigOperators
open SliwaSeventhFacet

private theorem frequency_pair_apply {K : ℕ} [NeZero K]
    (m : Settings) (q : Triple (ZMod K)) :
    sectorFrequencyTuple (frequencySector m q) m (sectorTime m q)=q :=
  sectorFrequencyTuple_unique _ _ _ rfl

private def frequencyEquiv {K : ℕ} [NeZero K] (m : Settings) :
    Shift K × ZMod K ≃ Triple (ZMod K) where
  toFun p := sectorFrequencyTuple p.1 m p.2
  invFun q := (frequencySector m q,sectorTime m q)
  left_inv p := by
    apply Prod.ext
    · exact sectorFrequencyTuple_spec _ _ _
    · exact signedCoordinate_twice m.2.2 p.2
  right_inv := frequency_pair_apply m

noncomputable def SliwaSeventhFacet.tableSettingChar {K : ℕ} [NeZero K]
    (q o : Triple (ZMod K)) : ℂ :=
  cyclicChar q.1 o.1*cyclicChar q.2.1 o.2.1*cyclicChar q.2.2 o.2.2

theorem SliwaSeventhFacet.tableSettingChar_orthogonal {K : ℕ} [NeZero K] (o u : Triple (ZMod K)) :
    (∑ q : Triple (ZMod K), tableSettingChar q o * tableSettingChar (-q) u) =
      if o=u then (K:ℂ)^3 else 0 := by
  have hc (p x y : ZMod K) :
      cyclicChar p x * cyclicChar (-p) y=cyclicChar x p * cyclicChar (-y) p := by
    have h₁ : p*x=x*p := by ring
    have h₂ : (-p)*y=(-y)*p := by ring
    rw [cyclicChar,cyclicChar,cyclicChar,cyclicChar,h₁,h₂]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,tableSettingChar,Prod.fst_neg,Prod.snd_neg]
  have he (q r s : ZMod K) :
      cyclicChar q o.1 * cyclicChar r o.2.1 * cyclicChar s o.2.2 *
        (cyclicChar (-q) u.1 * cyclicChar (-r) u.2.1 * cyclicChar (-s) u.2.2) =
      (cyclicChar o.1 q * cyclicChar (-u.1) q) *
        (cyclicChar o.2.1 r * cyclicChar (-u.2.1) r) *
        (cyclicChar o.2.2 s * cyclicChar (-u.2.2) s) := by
    rw [← hc,← hc,← hc]
    ring
  simp only [he]
  have hprod :
      (∑ q : ZMod K, ∑ r : ZMod K, ∑ s : ZMod K,
        (cyclicChar o.1 q * cyclicChar (-u.1) q) *
        (cyclicChar o.2.1 r * cyclicChar (-u.2.1) r) *
        (cyclicChar o.2.2 s * cyclicChar (-u.2.2) s)) =
      (∑ q : ZMod K, cyclicChar o.1 q*cyclicChar (-u.1) q)*
      (∑ r : ZMod K, cyclicChar o.2.1 r*cyclicChar (-u.2.1) r)*
      (∑ s : ZMod K, cyclicChar o.2.2 s*cyclicChar (-u.2.2) s) := by
    calc
      _ = ∑ q : ZMod K, ∑ r : ZMod K, (cyclicChar o.1 q * cyclicChar (-u.1) q) *
          (cyclicChar o.2.1 r * cyclicChar (-u.2.1) r) *
          (∑ s : ZMod K, cyclicChar o.2.2 s * cyclicChar (-u.2.2) s) := by
        simp only [Finset.mul_sum]
      _ = _ := by simp only [← Finset.sum_mul, ← Finset.mul_sum]
  rw [hprod,cyclicChar_orthogonal,cyclicChar_orthogonal,cyclicChar_orthogonal]
  simp only [Prod.ext_iff]
  split <;> split <;> split <;> simp_all [pow_succ]

theorem SliwaSeventhFacet.setting_table_expansion {K : ℕ} [NeZero K]
    (W : Settings → Triple (ZMod K) → ℂ) :
    ∃ w : Settings → Triple (ZMod K) → ℂ, ∀ a : CyclicStrategy K,
      (∑ m, W m (cyclicObserve m a)) =
        ∑ m : Settings, ∑ q : Triple (ZMod K), w m q * settingChar m q a := by
  classical
  refine ⟨fun m q => ((K:ℂ)^3)⁻¹ * ∑ o, W m o * tableSettingChar (-q) o,?_⟩
  intro a
  apply Finset.sum_congr rfl
  intro m _
  let u := cyclicObserve m a
  have hq (q : Triple (ZMod K)) : settingChar m q a=tableSettingChar q u := rfl
  have hi (q : Triple (ZMod K)) :
      (((K:ℂ)^3)⁻¹ * ∑ o, W m o * tableSettingChar (-q) o) * settingChar m q a =
        ∑ o, (((K:ℂ)^3)⁻¹ * W m o) * (tableSettingChar q u * tableSettingChar (-q) o) := by
    rw [hq,Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro o _
    ring
  simp only [hi]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,tableSettingChar_orthogonal]
  simp only [mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  field_simp [NeZero.ne (K:ℂ)]
  rfl

theorem SliwaSeventhFacet.setting_expansion_sectors {K : ℕ} [NeZero K]
    (w : Settings → Triple (ZMod K) → ℂ) (a : CyclicStrategy K) :
    (∑ m : Settings, ∑ q : Triple (ZMod K), w m q * settingChar m q a) =
    ∑ p : Shift K, ∑ m : Settings, ∑ t : ZMod K,
      w m (sectorFrequencyTuple p m t)*settingChar m (sectorFrequencyTuple p m t) a := by
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  have h := (Equiv.sum_comp (frequencyEquiv m) (fun q => w m q * settingChar m q a)).symm
  conv_rhs at h => rw [Fintype.sum_prod_type]
  exact h
