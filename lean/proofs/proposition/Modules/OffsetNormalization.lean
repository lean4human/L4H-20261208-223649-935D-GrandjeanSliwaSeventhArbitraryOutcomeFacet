import SectorRotation

open scoped BigOperators
open SliwaSeventhFacet

private noncomputable def shiftOffsets {K : ℕ} [NeZero K]
    (r : ZMod K) (F : SectorSeq K) : SectorSeq K where
  f x := cyclicChar r x * F.f x
  g x := cyclicChar (-r) x * F.g x
  A x := cyclicChar r x * F.A x
  B x := cyclicChar r x * F.B x
  C x := cyclicChar r x * F.C x
  P x := cyclicChar r x * F.P x
  Q x := cyclicChar r x * F.Q x
  R x := cyclicChar r x * F.R x

private theorem shifted_offsets_value {K : ℕ} [NeZero K] (q : Triple (ZMod K)) (r : ZMod K)
    (F : SectorSeq K) (s t : ZMod K) (d : Triple (ZMod K)) (hd : d.1+d.2.1+d.2.2=s+t) :
    sectorOrbitValue (q.1+r,q.2.1+r,q.2.2+r) (shiftOffsets r F) s t d =
      cyclicChar r s * sectorOrbitValue q F s t d := by
  have fac (u x : ZMod K) : cyclicChar (u+r) x=cyclicChar u x*cyclicChar r x := by
    simp only [cyclicChar,add_mul,AddChar.map_add_eq_mul]
  have diag : cyclicChar r d.1*cyclicChar r d.2.1*cyclicChar r d.2.2*cyclicChar (-r) t=
      cyclicChar r s := by
    simp only [cyclicChar,← AddChar.map_add_eq_mul]
    congr 1
    linear_combination r*hd
  have sing (x : ZMod K) : cyclicChar r x*cyclicChar r (s-x)=cyclicChar r s := by
    rw [mul_comm,cyclicChar_sub_mul]
  have doub (x y z : ZMod K) (hs : x+y+z=s+t) :
      cyclicChar r (y-(t-x))*cyclicChar r (z-(t-x))*cyclicChar r (t-x)=cyclicChar r s := by
    simp only [cyclicChar,← AddChar.map_add_eq_mul]
    congr 1
    linear_combination r*hs
  simp only [sectorOrbitValue,shiftOffsets,residueTriple,fac]
  linear_combination
    (cyclicChar q.1 d.1*cyclicChar q.2.1 d.2.1*cyclicChar q.2.2 d.2.2*F.g t)*diag +
    (cyclicChar q.1 d.1*F.A (s-d.1))*sing d.1 +
    (cyclicChar q.2.1 d.2.1*F.B (s-d.2.1))*sing d.2.1 +
    (cyclicChar q.2.2 d.2.2*F.C (s-d.2.2))*sing d.2.2 +
    (cyclicChar q.2.1 (d.2.1-(t-d.1))*cyclicChar q.2.2 (d.2.2-(t-d.1))*F.P (t-d.1))*
      doub d.1 d.2.1 d.2.2 hd +
    (cyclicChar q.1 (d.1-(t-d.2.1))*cyclicChar q.2.2 (d.2.2-(t-d.2.1))*F.Q (t-d.2.1))*
      doub d.2.1 d.1 d.2.2 (by linear_combination hd) +
    (cyclicChar q.1 (d.1-(t-d.2.2))*cyclicChar q.2.1 (d.2.1-(t-d.2.2))*F.R (t-d.2.2))*
      doub d.2.2 d.1 d.2.1 (by linear_combination hd)

theorem SliwaSeventhFacet.repeated_after_shift {K : ℕ} [NeZero K] (hK : 5≤K)
    (u v : ZMod K) (hne : u≠v) (F : SectorSeq K)
    (hz : VanishesOnSaturators (u,v,v) F) :
    ∀ s t d, d.1+d.2.1+d.2.2=s+t → sectorOrbitValue (u,v,v) F s t d=0 := by
  have hcalc (s t : ZMod K) (d : Triple (ZMod K)) (hd : d.1+d.2.1+d.2.2=s+t) :
      sectorOrbitValue (u-v,0,0) (shiftOffsets (-v) F) s t d =
        cyclicChar (-v) s * sectorOrbitValue (u,v,v) F s t d := by
    simpa only [sub_eq_add_neg,add_neg_cancel] using shifted_offsets_value (u,v,v) (-v) F s t d hd
  have h : VanishesOnSaturators (u-v,0,0) (shiftOffsets (-v) F) := by
    intro a
    rw [hcalc _ _ _ (cyclic_total (toCyclic a.val)),hz a,mul_zero]
  intro s t d hd
  have h' := repeated_first_offset_zero hK (u-v) (sub_ne_zero.mpr hne) _ h s t d hd
  rw [hcalc _ _ _ hd] at h'
  exact (mul_eq_zero.mp h').resolve_left (cyclicChar_ne_zero _ _)

theorem SliwaSeventhFacet.sector_rotated_zero {K : ℕ} [NeZero K] (q : Triple (ZMod K)) (F : SectorSeq K)
    (h : ∀ s t d, d.1+d.2.1+d.2.2=s+t →
      sectorOrbitValue (rotateTriple q) (rotateSector F) s t d=0) :
    ∀ s t d, d.1+d.2.1+d.2.2=s+t → sectorOrbitValue q F s t d=0 := by
  intro s t d hd
  rw [← rotateSector_value]
  exact h s t (rotateTriple d) (by unfold rotateTriple; linear_combination hd)
