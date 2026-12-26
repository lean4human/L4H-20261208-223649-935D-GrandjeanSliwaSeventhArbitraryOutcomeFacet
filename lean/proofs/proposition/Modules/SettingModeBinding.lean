import SectorSums

open scoped BigOperators
open SliwaSeventhFacet

def SliwaSeventhFacet.signedCoordinate {K : ℕ} (i : Fin 2) (x : ZMod K) : ZMod K :=
  if i=0 then x else -x

theorem SliwaSeventhFacet.signedCoordinate_twice {K : ℕ} (i : Fin 2) (x : ZMod K) :
    signedCoordinate i (signedCoordinate i x)=x := by
  by_cases h : i=0 <;> simp [signedCoordinate,h]

def SliwaSeventhFacet.sectorFrequencyTuple {K : ℕ} (p : Shift K) (m : Settings) (t : ZMod K) :
    ZMod K × ZMod K × ZMod K :=
  (signedCoordinate m.1 (t+p.1),signedCoordinate m.2.1 (t+p.2),signedCoordinate m.2.2 t)

theorem SliwaSeventhFacet.sectorFrequencyTuple_spec {K : ℕ} (p : Shift K) (m : Settings)
    (t : ZMod K) : frequencySector m (sectorFrequencyTuple p m t)=p := by
  change (signedCoordinate m.1 (signedCoordinate m.1 (t+p.1))-signedCoordinate m.2.2 (signedCoordinate m.2.2 t),
    signedCoordinate m.2.1 (signedCoordinate m.2.1 (t+p.2))-signedCoordinate m.2.2 (signedCoordinate m.2.2 t))=p
  simp [signedCoordinate_twice]

def SliwaSeventhFacet.sectorTime {K : ℕ} (m : Settings)
    (q : ZMod K × ZMod K × ZMod K) : ZMod K :=
  signedCoordinate m.2.2 q.2.2

theorem SliwaSeventhFacet.sectorFrequencyTuple_unique {K : ℕ} (p : Shift K) (m : Settings)
    (q : ZMod K × ZMod K × ZMod K) (h : frequencySector m q=p) :
    sectorFrequencyTuple p m (sectorTime m q)=q := by
  rw [← h]
  let t := signedCoordinate m.2.2 q.2.2
  change (signedCoordinate m.1 (t+(signedCoordinate m.1 q.1-t)),
    signedCoordinate m.2.1 (t+(signedCoordinate m.2.1 q.2.1-t)),
    signedCoordinate m.2.2 t)=q
  simp [t,signedCoordinate_twice]

noncomputable def SliwaSeventhFacet.sectorPhase {K : ℕ} [NeZero K] (p : Shift K)
    (a : CyclicStrategy K) : ℂ :=
  cyclicChar p.1 (a.1 0)*cyclicChar p.2 (a.2.1 0)

noncomputable def SliwaSeventhFacet.settingOrbitPhase {K : ℕ} [NeZero K] (p : Shift K)
    (m : Settings) (d : ZMod K × ZMod K × ZMod K) : ℂ :=
  cyclicChar (-p.1) (if m.1=0 then 0 else d.1) *
    cyclicChar (-p.2) (if m.2.1=0 then 0 else d.2.1)

theorem SliwaSeventhFacet.cyclicChar_ne_zero {K : ℕ} [NeZero K] (q x : ZMod K) :
    cyclicChar q x ≠ 0 := by
  rw [cyclicChar, ZMod.stdAddChar_apply]
  exact (Circle.coe_ne_zero _)

theorem SliwaSeventhFacet.settingChar_sector_coords {K : ℕ} [NeZero K] (p : Shift K)
    (m : Settings) (t : ZMod K) (a : CyclicStrategy K) :
    settingChar m (sectorFrequencyTuple p m t) a =
      sectorPhase p a * settingOrbitPhase p m (cyclicParties a) *
        cyclicChar t (signedSettingSum m a) := by
  obtain ⟨i,j,k⟩ := m
  unfold settingChar sectorFrequencyTuple sectorPhase settingOrbitPhase cyclicParties signedSettingSum
  have ht (x : Fin 2) : x=0 ∨ x=1 := by omega
  rcases ht i with rfl|rfl <;> rcases ht j with rfl|rfl <;> rcases ht k with rfl|rfl <;>
    norm_num [signedCoordinate,cyclicChar,← AddChar.map_add_eq_mul] <;> congr 1 <;> ring

noncomputable def SliwaSeventhFacet.sectorSeries {K : ℕ} [NeZero K]
    (w : Settings → ZMod K → ℂ) (m : Settings) (u : ZMod K) : ℂ :=
  ∑ t, w m t * cyclicChar t u

theorem SliwaSeventhFacet.setting_sector_series {K : ℕ} [NeZero K]
    (p : Shift K) (w : Settings → ZMod K → ℂ) (a : CyclicStrategy K) :
    (∑ m : Settings, ∑ t : ZMod K, w m t * settingChar m (sectorFrequencyTuple p m t) a) =
      sectorPhase p a *
        ∑ m : Settings, settingOrbitPhase p m (cyclicParties a) *
          sectorSeries w m (signedSettingSum m a) := by
  simp only [sectorSeries,settingChar_sector_coords,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro t _
  ring
