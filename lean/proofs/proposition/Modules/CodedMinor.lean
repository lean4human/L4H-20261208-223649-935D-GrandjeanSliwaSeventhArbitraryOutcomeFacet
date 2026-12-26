import LargeFacet

open scoped BigOperators
open SliwaSeventhFacet

abbrev SliwaSeventhFacet.readDigit (b n i : ℕ) : ℕ := n/b^i%b

def SliwaSeventhFacet.readSite (K : ℕ) (hK : 0<K) (r a : ℕ) : Site K :=
  fun x => ⟨readDigit K r (a+x.val),Nat.mod_lt _ hK⟩

def SliwaSeventhFacet.readStrategy (K : ℕ) (hK : 0<K) (r : ℕ) : Strategy K :=
  (readSite K hK r 0,readSite K hK r 2,readSite K hK r 4)

def SliwaSeventhFacet.readSiteIndex (K : ℕ) (hK : 2≤K) (v : ℕ) (hv : v<2*K-1) : SiteIndex K :=
  if h : v=0 then none else
    if h' : v<K then some (0,⟨⟨v,h'⟩,h⟩)
    else some (1,⟨⟨v-K+1,by omega⟩,by simp⟩)

def SliwaSeventhFacet.readColumn (K : ℕ) (hK : 2≤K) (c : ℕ) : ProductIndex K :=
  let d := 2*K-1
  (readSiteIndex K hK (readDigit d c 0) (Nat.mod_lt _ (by dsimp [d]; omega)),
   readSiteIndex K hK (readDigit d c 1) (Nat.mod_lt _ (by dsimp [d]; omega)),
   readSiteIndex K hK (readDigit d c 2) (Nat.mod_lt _ (by dsimp [d]; omega)))

def SliwaSeventhFacet.codeIndicator (K r a v : ℕ) : Bool :=
  if v=0 then true else
    if v<K then readDigit K r a == v else readDigit K r (a+1) == v-K+1

def SliwaSeventhFacet.codeEntry (K r c : ℕ) : Bool :=
  let d := 2*K-1
  codeIndicator K r 0 (readDigit d c 0) &&
  codeIndicator K r 2 (readDigit d c 1) &&
  codeIndicator K r 4 (readDigit d c 2)

private theorem site_from_code (K : ℕ) (hK : 2≤K) (r a v : ℕ) (hv : v<2*K-1) :
    siteColumn (readSiteIndex K hK v hv) (readSite K (by omega) r a) =
      if codeIndicator K r a v then 1 else 0 := by
  unfold readSiteIndex codeIndicator
  split
  · simp [siteColumn]
  · split
    · simp [siteColumn,siteIndicator,readSite,Fin.ext_iff]
    · simp [siteColumn,siteIndicator,readSite,Fin.ext_iff]

theorem SliwaSeventhFacet.product_from_code (K : ℕ) (hK : 2≤K) (r c : ℕ) :
    productColumn (readColumn K hK c) (readStrategy K (by omega) r) =
      (((if codeEntry K r c then 1 else 0):ℤ):ℝ) := by
  simp only [productColumn,readColumn,readStrategy,codeEntry]
  rw [site_from_code K hK,site_from_code K hK,site_from_code K hK]
  have hb (a b c : Bool) :
      (if a then (1:ℝ) else 0) * ((if b then 1 else 0) * (if c then 1 else 0)) =
        (((if a && b && c then 1 else 0):ℤ):ℝ) := by
    cases a <;> cases b <;> cases c <;> norm_num
  exact hb _ _ _

private def stratumDecidable (K s t : ℤ) (d : Triple ℤ) :
    Decidable (saturationStratum K s t d) := by
  unfold saturationStratum inBox onAxis
  infer_instance

def SliwaSeventhFacet.codeSaturates (K : ℕ) (hK : 0<K) (r : ℕ) : Bool :=
  let a := readStrategy K hK r
  @decide _ (stratumDecidable (K:ℤ) (baseSum a) (otherSum a) (partySums a))

theorem SliwaSeventhFacet.codeSaturates_sound (K : ℕ) (hK : 0<K) (r : ℕ)
    (h : codeSaturates K hK r=true) :
    saturationStratum (K:ℤ) (baseSum (readStrategy K hK r)) (otherSum (readStrategy K hK r))
      (partySums (readStrategy K hK r)) :=
  @of_decide_eq_true _ (stratumDecidable (K:ℤ) (baseSum (readStrategy K hK r))
    (otherSum (readStrategy K hK r)) (partySums (readStrategy K hK r))) h

def SliwaSeventhFacet.codedIntMatrix {n : ℕ} (K : ℕ) (rows cols : Fin n → ℕ) :
    Matrix (Fin n) (Fin n) ℤ := fun i j => if codeEntry K (rows i) (cols j) then 1 else 0

theorem SliwaSeventhFacet.facet_from_coded_det (K p : ℕ) (hK : 2≤K)
    (rows cols : Fin ((2*K-1)^3-1) → ℕ)
    (hs : ∀ i, codeSaturates K (by omega) (rows i)=true)
    (hd : ((codedIntMatrix K rows cols).map (Int.castRingHom (ZMod p))).det≠0) :
    Module.finrank ℝ (vectorSpan ℝ (equalityFace K))+1 =
      Module.finrank ℝ (vectorSpan ℝ (localPolytope K)) := by
  apply facet_from_large_minor hK
    (fun i => ⟨readStrategy K (by omega) (rows i),codeSaturates_sound K _ (rows i) (hs i)⟩)
    (fun i => readColumn K hK (cols i)) (codedIntMatrix K rows cols) _ hd
  intro i j
  exact (product_from_code K hK (rows i) (cols j)).symm
