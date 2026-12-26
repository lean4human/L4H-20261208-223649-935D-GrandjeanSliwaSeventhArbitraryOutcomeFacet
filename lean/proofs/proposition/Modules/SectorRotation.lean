import RepeatedFirst

open SliwaSeventhFacet

theorem SliwaSeventhFacet.rotate_stratum (K s t : ℤ) (d : Triple ℤ)
    (h : saturationStratum K s t d) :
    saturationStratum K s t (d.2.1,d.2.2,d.1) := by
  rcases h with ⟨hs,ht,hbox,hT⟩ | ⟨hs,ht,hax | ⟨hbox,hT⟩⟩ | ⟨hs,ht,hd⟩
  · exact Or.inl ⟨hs,ht,⟨hbox.2.1,hbox.2.2,hbox.1⟩,by unfold tripleTotal at *; linarith⟩
  · refine Or.inr (Or.inl ⟨hs,ht,Or.inl ?_⟩)
    rcases hax with rfl | rfl | rfl
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inl ⟨hs,ht,Or.inr ⟨⟨hbox.2.1,hbox.2.2,hbox.1⟩,
      by unfold tripleTotal at *; linarith⟩⟩)
  · exact Or.inr (Or.inr ⟨hs,ht,by rw [hd]⟩)

def SliwaSeventhFacet.rotateTriple {R : Type*} (x : Triple R) : Triple R :=
  (x.2.1,x.2.2,x.1)

def SliwaSeventhFacet.rotateSaturator {K : ℕ} (a : Saturator K) : Saturator K := by
  refine ⟨rotateTriple a.val,?_⟩
  have hs : baseSum (rotateTriple a.val)=baseSum a.val := by
    unfold baseSum rotateTriple
    congr 1
    ring
  have ht : otherSum (rotateTriple a.val)=otherSum a.val := by
    unfold otherSum rotateTriple
    congr 1
    ring
  rw [hs,ht]
  exact rotate_stratum _ _ _ _ a.property

def SliwaSeventhFacet.rotateSector {K : ℕ} (F : SectorSeq K) : SectorSeq K where
  f := F.f
  g := F.g
  A := F.B
  B := F.C
  C := F.A
  P := F.Q
  Q := F.R
  R := F.P

theorem SliwaSeventhFacet.rotateSector_value {K : ℕ} [NeZero K]
    (q : Triple (ZMod K)) (F : SectorSeq K) (s t : ZMod K) (d : Triple (ZMod K)) :
    sectorOrbitValue (rotateTriple q) (rotateSector F) s t (rotateTriple d) =
      sectorOrbitValue q F s t d := by
  simp only [rotateTriple,rotateSector,sectorOrbitValue,residueTriple]
  ring

theorem SliwaSeventhFacet.rotateSector_vanishes {K : ℕ} [NeZero K]
    {q : Triple (ZMod K)} {F : SectorSeq K} (hz : VanishesOnSaturators q F) :
    VanishesOnSaturators (rotateTriple q) (rotateSector F) := by
  intro a
  let b := rotateSaturator (rotateSaturator a)
  have h0 : cyclicBase (toCyclic b.val)=cyclicBase (toCyclic a.val) := by
    simp only [b,rotateSaturator,rotateTriple,cyclicBase,toCyclic]
    ring
  have h1 : cyclicOther (toCyclic b.val)=cyclicOther (toCyclic a.val) := by
    simp only [b,rotateSaturator,rotateTriple,cyclicOther,toCyclic]
    ring
  have hd : rotateTriple (cyclicParties (toCyclic b.val))=cyclicParties (toCyclic a.val) := rfl
  rw [← h0,← h1,← hd,rotateSector_value]
  exact hz b
