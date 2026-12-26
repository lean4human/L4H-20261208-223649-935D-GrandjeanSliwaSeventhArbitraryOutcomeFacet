import SixSeparators

open scoped BigOperators
open SliwaSeventhFacet

abbrev SliwaSeventhFacet.Triple (R : Type*) := R × R × R

def SliwaSeventhFacet.residueTriple {K : ℕ}
    (s : ZMod K) (d : Triple (ZMod K)) : Triple (ZMod K) :=
  (s-d.1,s-d.2.1,s-d.2.2)

theorem SliwaSeventhFacet.cyclic_total {K : ℕ} (a : CyclicStrategy K) :
    let d := cyclicParties a
    d.1+d.2.1+d.2.2=cyclicBase a+cyclicOther a := by
  simp only [cyclicParties,cyclicBase,cyclicOther]
  ring

theorem SliwaSeventhFacet.cyclicChar_mul_pow {K : ℕ} [NeZero K] (q x : ZMod K) (n : ℕ) :
    cyclicChar q ((n : ZMod K)*x) = (cyclicChar q x)^n := by
  induction n with
  | zero => simp [cyclicChar]
  | succ n ih => simp [Nat.cast_succ,add_mul,cyclicChar_add,ih,pow_succ]

theorem SliwaSeventhFacet.cyclicChar_nat {K : ℕ} [NeZero K] (q : ZMod K) (n : ℕ) :
    cyclicChar q (n : ZMod K) = (cyclicChar q 1)^n := by
  simpa only [mul_one] using cyclicChar_mul_pow q 1 n

/-- The eight sequences in the distinct-sector calculation. The last three are
already twisted by the two complementary character factors. -/
structure SliwaSeventhFacet.SectorSeq (K : ℕ) where
  f : ZMod K → ℂ
  g : ZMod K → ℂ
  A : ZMod K → ℂ
  B : ZMod K → ℂ
  C : ZMod K → ℂ
  P : ZMod K → ℂ
  Q : ZMod K → ℂ
  R : ZMod K → ℂ

noncomputable def SliwaSeventhFacet.sectorOrbitValue {K : ℕ} [NeZero K]
    (q : Triple (ZMod K)) (F : SectorSeq K) (s t : ZMod K) (d : Triple (ZMod K)) : ℂ :=
  let u := residueTriple s d
  let v := residueTriple t d
  F.f s + cyclicChar q.1 d.1 * cyclicChar q.2.1 d.2.1 * cyclicChar q.2.2 d.2.2 * F.g t +
    (cyclicChar q.1 d.1 * F.A u.1 + cyclicChar q.2.1 d.2.1 * F.B u.2.1 +
      cyclicChar q.2.2 d.2.2 * F.C u.2.2) +
    (cyclicChar q.2.1 (d.2.1-v.1) * cyclicChar q.2.2 (d.2.2-v.1) * F.P v.1 +
      cyclicChar q.1 (d.1-v.2.1) * cyclicChar q.2.2 (d.2.2-v.2.1) * F.Q v.2.1 +
      cyclicChar q.1 (d.1-v.2.2) * cyclicChar q.2.1 (d.2.1-v.2.2) * F.R v.2.2)

noncomputable def SliwaSeventhFacet.sectorSeqOfCoefficients {K : ℕ} [NeZero K]
    (p : Shift K) (w : Settings → ZMod K → ℂ) : SectorSeq K where
  f := sectorSeries w (0,0,0)
  g t := sectorSeries w (1,1,1) (-t)
  A := sectorSeries w (1,0,0)
  B := sectorSeries w (0,1,0)
  C := sectorSeries w (0,0,1)
  P u := cyclicChar (-p.2) u * sectorSeries w (0,1,1) (-u)
  Q u := cyclicChar (-p.1) u * sectorSeries w (1,0,1) (-u)
  R u := cyclicChar (-p.1) u * cyclicChar (-p.2) u * sectorSeries w (1,1,0) (-u)

theorem SliwaSeventhFacet.cyclicChar_sub_mul {K : ℕ} [NeZero K] (q x y : ZMod K) :
    cyclicChar q (x-y) * cyclicChar q y = cyclicChar q x := by
  rw [← cyclicChar_add,sub_add_cancel]

theorem SliwaSeventhFacet.sector_modes_as_orbit {K : ℕ} [NeZero K]
    (p : Shift K) (w : Settings → ZMod K → ℂ) (a : CyclicStrategy K) :
    (∑ m : Settings, ∑ t : ZMod K, w m t * settingChar m (sectorFrequencyTuple p m t) a) =
      sectorPhase p a * sectorOrbitValue (-p.1,-p.2,0)
        (sectorSeqOfCoefficients p w) (cyclicBase a) (cyclicOther a) (cyclicParties a) := by
  rw [setting_sector_series]
  congr 1
  have hs := signedSettingSum_coordinates a
  simp only [Fintype.sum_prod_type,Fin.sum_univ_two,hs.1,hs.2.1,hs.2.2.1,hs.2.2.2.1,
    hs.2.2.2.2.1,hs.2.2.2.2.2.1,hs.2.2.2.2.2.2.1,hs.2.2.2.2.2.2.2]
  norm_num [settingOrbitPhase,sectorOrbitValue,sectorSeqOfCoefficients,residueTriple,
    show ∀ x : ZMod K, cyclicChar 0 x=1 by intro x; simp [cyclicChar],
    show ∀ q : ZMod K, cyclicChar q 0=1 by intro q; simp [cyclicChar]]
  have h₁ := cyclicChar_sub_mul (-p.1) (cyclicParties a).1 (cyclicOther a-(cyclicParties a).2.1)
  have h₂ := cyclicChar_sub_mul (-p.2) (cyclicParties a).2.1 (cyclicOther a-(cyclicParties a).1)
  have h₃ := cyclicChar_sub_mul (-p.1) (cyclicParties a).1 (cyclicOther a-(cyclicParties a).2.2)
  have h₄ := cyclicChar_sub_mul (-p.2) (cyclicParties a).2.1 (cyclicOther a-(cyclicParties a).2.2)
  linear_combination
    -sectorSeries w (1,0,1) ((cyclicParties a).2.1-cyclicOther a)*h₁
    -sectorSeries w (0,1,1) ((cyclicParties a).1-cyclicOther a)*h₂
    -sectorSeries w (1,1,0) ((cyclicParties a).2.2-cyclicOther a)*
      (cyclicChar (-p.2) ((cyclicParties a).2.1-(cyclicOther a-(cyclicParties a).2.2)) *
        cyclicChar (-p.2) (cyclicOther a-(cyclicParties a).2.2)*h₃ +
        cyclicChar (-p.1) (cyclicParties a).1*h₄)

theorem SliwaSeventhFacet.sectorOrbit_on_diagonal {K : ℕ} [NeZero K]
    (q : Triple (ZMod K)) (F : SectorSeq K) (e : Triple ℕ) :
    let n := chartSum e
    let s := (n : ZMod K)
    let d : Triple (ZMod K) := (s-e.1,s-e.2.1,s-e.2.2)
    sectorOrbitValue q F s s d =
      distinctChart (cyclicChar q.1 1) (cyclicChar q.2.1 1) (cyclicChar q.2.2 1)
        (fun x => F.f x) (fun x => F.g x) (fun x => F.A x) (fun x => F.B x)
        (fun x => F.C x) (fun x => F.P x) (fun x => F.Q x) (fun x => F.R x) e := by
  rcases e with ⟨x,y,z⟩
  dsimp only [sectorOrbitValue,residueTriple,distinctChart,chartSum]
  simp only [sub_sub_cancel,Nat.cast_add]
  have e₁ : (x:ZMod K)+y+z-x=y+z := by ring
  have e₂ : (x:ZMod K)+y+z-y=x+z := by ring
  have e₃ : (x:ZMod K)+y+z-z=x+y := by ring
  rw [e₁,e₂,e₃]
  have e₄ : (x:ZMod K)+z-x=z := by ring
  have e₅ : (x:ZMod K)+y-x=y := by ring
  have e₆ : (y:ZMod K)+z-y=z := by ring
  have e₇ : (x:ZMod K)+y-y=x := by ring
  have e₈ : (y:ZMod K)+z-z=y := by ring
  have e₉ : (x:ZMod K)+z-z=x := by ring
  simp only [e₄,e₅,e₆,e₇,e₈,e₉,cyclicChar_add,cyclicChar_nat,mul_pow]
  ring
