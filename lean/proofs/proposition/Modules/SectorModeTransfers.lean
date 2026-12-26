import SectorCoordinates

open scoped BigOperators
open SliwaSeventhFacet

noncomputable def SliwaSeventhFacet.frequencyExp {K : ℕ} [NeZero K] (q : ZMod K)
    (r : ℂ) (x : ZMod K) : ℂ := r*cyclicChar q x

noncomputable def SliwaSeventhFacet.moveDiagonalModes {K : ℕ} [NeZero K] (q : Triple (ZMod K))
    (F : SectorSeq K) (α β : Fin 3 → ℂ) : SectorSeq K where
  f x := F.f x-(frequencyExp q.1 (α 0) x+frequencyExp q.2.1 (α 1) x+frequencyExp q.2.2 (α 2) x)
  g x := F.g x-(frequencyExp (-q.1) (β 0) x+frequencyExp (-q.2.1) (β 1) x+frequencyExp (-q.2.2) (β 2) x)
  A x := F.A x+frequencyExp q.1 (α 0) x
  B x := F.B x+frequencyExp q.2.1 (α 1) x
  C x := F.C x+frequencyExp q.2.2 (α 2) x
  P x := F.P x+frequencyExp (q.2.1+q.2.2-q.1) (β 0) x
  Q x := F.Q x+frequencyExp (q.1+q.2.2-q.2.1) (β 1) x
  R x := F.R x+frequencyExp (q.1+q.2.1-q.2.2) (β 2) x

private theorem transfer_double_general {K : ℕ} [NeZero K] (i j k x y z t : ZMod K) :
    cyclicChar j (y-(t-x))*cyclicChar k (z-(t-x))*cyclicChar (j+k-i) (t-x) =
      cyclicChar j y*cyclicChar k z*cyclicChar i (x-t) := by
  simp only [cyclicChar,← AddChar.map_add_eq_mul]
  congr 1
  ring

theorem SliwaSeventhFacet.moveDiagonalModes_value {K : ℕ} [NeZero K] (q : Triple (ZMod K))
    (F : SectorSeq K) (α β : Fin 3 → ℂ) (s t : ZMod K) (d : Triple (ZMod K)) :
    sectorOrbitValue q (moveDiagonalModes q F α β) s t d = sectorOrbitValue q F s t d := by
  simp only [sectorOrbitValue,moveDiagonalModes,residueTriple,frequencyExp]
  have ha (r x : ZMod K) : cyclicChar r x*cyclicChar r (s-x)=cyclicChar r s := by
    rw [mul_comm,cyclicChar_sub_mul]
  have hb (r x : ZMod K) : cyclicChar r x*cyclicChar (-r) t=cyclicChar r (x-t) := by
    simp only [cyclicChar,← AddChar.map_add_eq_mul]
    congr 1
    ring
  have H₁ := transfer_double_general q.1 q.2.1 q.2.2 d.1 d.2.1 d.2.2 t
  have H₂ := transfer_double_general q.2.1 q.1 q.2.2 d.2.1 d.1 d.2.2 t
  have H₃ := transfer_double_general q.2.2 q.1 q.2.1 d.2.2 d.1 d.2.1 t
  linear_combination
    (α 0)*ha q.1 d.1+(α 1)*ha q.2.1 d.2.1+(α 2)*ha q.2.2 d.2.2+
    (β 0)*(H₁-cyclicChar q.2.1 d.2.1*cyclicChar q.2.2 d.2.2*hb q.1 d.1)+
    (β 1)*(H₂-cyclicChar q.1 d.1*cyclicChar q.2.2 d.2.2*hb q.2.1 d.2.1)+
    (β 2)*(H₃-cyclicChar q.1 d.1*cyclicChar q.2.1 d.2.1*hb q.2.2 d.2.2)

/-- The phase identity joining two settings that differ only at a site of zero
frequency. Here the two frequency variables are the nonzero sites' offsets. -/
theorem SliwaSeventhFacet.transfer_axis_mode {K : ℕ} [NeZero K]
    (i j s t x y z : ZMod K) (ht : x+y+z=s+t) :
    cyclicChar j (y-(t-z))*cyclicChar i (x-(t-z))*cyclicChar i (t-z) =
      cyclicChar i x*cyclicChar j (s-x) := by
  simp only [cyclicChar,← AddChar.map_add_eq_mul]
  congr 1
  linear_combination j*ht
