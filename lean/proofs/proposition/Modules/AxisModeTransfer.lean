import SectorModeTransfers

open scoped BigOperators
open SliwaSeventhFacet

noncomputable def SliwaSeventhFacet.moveAxisModes {K : ℕ} [NeZero K] (q : Triple (ZMod K))
    (F : SectorSeq K) (A₁ A₂ B₁ B₂ C₁ C₂ : ℂ) : SectorSeq K where
  f := F.f
  g := F.g
  A u := F.A u-frequencyExp q.2.1 A₁ u-frequencyExp q.2.2 A₂ u
  B u := F.B u-frequencyExp q.1 B₁ u-frequencyExp q.2.2 B₂ u
  C u := F.C u-frequencyExp q.1 C₁ u-frequencyExp q.2.1 C₂ u
  P u := F.P u+frequencyExp q.2.1 B₂ u+frequencyExp q.2.2 C₂ u
  Q u := F.Q u+frequencyExp q.1 A₂ u+frequencyExp q.2.2 C₁ u
  R u := F.R u+frequencyExp q.1 A₁ u+frequencyExp q.2.1 B₁ u

theorem SliwaSeventhFacet.moveAxisModes_value {K : ℕ} [NeZero K] (q : Triple (ZMod K))
    (F : SectorSeq K) (A₁ A₂ B₁ B₂ C₁ C₂ : ℂ) (s t : ZMod K) (d : Triple (ZMod K))
    (hd : d.1+d.2.1+d.2.2=s+t) :
    sectorOrbitValue q (moveAxisModes q F A₁ A₂ B₁ B₂ C₁ C₂) s t d =
      sectorOrbitValue q F s t d := by
  simp only [sectorOrbitValue,moveAxisModes,residueTriple,frequencyExp]
  have hA₁ := transfer_axis_mode q.1 q.2.1 s t d.1 d.2.1 d.2.2 hd
  have hA₂ := transfer_axis_mode q.1 q.2.2 s t d.1 d.2.2 d.2.1 (by linear_combination hd)
  have hB₁ := transfer_axis_mode q.2.1 q.1 s t d.2.1 d.1 d.2.2 (by linear_combination hd)
  have hB₂ := transfer_axis_mode q.2.1 q.2.2 s t d.2.1 d.2.2 d.1 (by linear_combination hd)
  have hC₁ := transfer_axis_mode q.2.2 q.1 s t d.2.2 d.1 d.2.1 (by linear_combination hd)
  have hC₂ := transfer_axis_mode q.2.2 q.2.1 s t d.2.2 d.2.1 d.1 (by linear_combination hd)
  linear_combination A₁*hA₁+A₂*hA₂+B₁*hB₁+B₂*hB₂+C₁*hC₁+C₂*hC₂
