import CyclicFourier

open scoped BigOperators
open SliwaSeventhFacet

abbrev SliwaSeventhFacet.CyclicStrategy (K : ℕ) :=
  (Fin 2 → ZMod K) × (Fin 2 → ZMod K) × (Fin 2 → ZMod K)
abbrev SliwaSeventhFacet.Shift (K : ℕ) := ZMod K × ZMod K

def SliwaSeventhFacet.toCyclic {K : ℕ} (a : Strategy K) : CyclicStrategy K :=
  (fun x => (a.1 x).val, fun x => (a.2.1 x).val, fun x => (a.2.2 x).val)

def SliwaSeventhFacet.fromCyclic {K : ℕ} [NeZero K] (a : CyclicStrategy K) : Strategy K :=
  (fun x => ⟨(a.1 x).val,ZMod.val_lt _⟩, fun x => ⟨(a.2.1 x).val,ZMod.val_lt _⟩,
    fun x => ⟨(a.2.2 x).val,ZMod.val_lt _⟩)

theorem SliwaSeventhFacet.toCyclic_fromCyclic {K : ℕ} [NeZero K] (a : CyclicStrategy K) :
    toCyclic (fromCyclic a) = a := by
  rcases a with ⟨a,b,c⟩
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> funext x <;> simp [toCyclic,fromCyclic]

theorem SliwaSeventhFacet.fromCyclic_toCyclic {K : ℕ} [NeZero K] (a : Strategy K) :
    fromCyclic (toCyclic a) = a := by
  rcases a with ⟨a,b,c⟩
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> funext x <;> apply Fin.ext <;>
    simp [fromCyclic,toCyclic,ZMod.val_natCast_of_lt (Fin.isLt _)]

def SliwaSeventhFacet.cyclicBase {K : ℕ} (a : CyclicStrategy K) : ZMod K :=
  a.1 0+a.2.1 0+a.2.2 0

def SliwaSeventhFacet.cyclicOther {K : ℕ} (a : CyclicStrategy K) : ZMod K :=
  a.1 1+a.2.1 1+a.2.2 1

def SliwaSeventhFacet.cyclicParties {K : ℕ} (a : CyclicStrategy K) : ZMod K × ZMod K × ZMod K :=
  (a.1 0+a.1 1,a.2.1 0+a.2.1 1,a.2.2 0+a.2.2 1)

theorem SliwaSeventhFacet.baseSum_as_cyclic {K : ℕ} [NeZero K] (a : Strategy K) :
    baseSum a = ((cyclicBase (toCyclic a)).val : ℤ) := by
  rw [baseSum,← ZMod.val_intCast]
  simp [cyclicBase,toCyclic,Int.cast_natCast]

theorem SliwaSeventhFacet.otherSum_as_cyclic {K : ℕ} [NeZero K] (a : Strategy K) :
    otherSum a = ((cyclicOther (toCyclic a)).val : ℤ) := by
  rw [otherSum,← ZMod.val_intCast]
  simp [cyclicOther,toCyclic,Int.cast_natCast]

theorem SliwaSeventhFacet.partySums_as_cyclic {K : ℕ} [NeZero K] (a : Strategy K) :
    partySums a = (let d := cyclicParties (toCyclic a)
      ((d.1.val : ℤ),(d.2.1.val : ℤ),(d.2.2.val : ℤ))) := by
  unfold partySums
  simp only [← ZMod.val_intCast,Int.cast_add,Int.cast_natCast,cyclicParties,toCyclic]

def SliwaSeventhFacet.shiftSite {K : ℕ} (h : ZMod K) (a : Fin 2 → ZMod K) : Fin 2 → ZMod K :=
  fun x => a x + if x = 0 then h else -h

def SliwaSeventhFacet.shiftCyclic {K : ℕ} (h : Shift K) (a : CyclicStrategy K) :
    CyclicStrategy K :=
  (shiftSite h.1 a.1,shiftSite h.2 a.2.1,shiftSite (-h.1-h.2) a.2.2)

theorem SliwaSeventhFacet.shiftCyclic_add {K : ℕ} (h k : Shift K) (a : CyclicStrategy K) :
    shiftCyclic (h+k) a = shiftCyclic h (shiftCyclic k a) := by
  apply Prod.ext
  · funext x
    by_cases hx : x = 0 <;> simp [shiftCyclic,shiftSite,hx] <;> abel
  · apply Prod.ext
    · funext x
      by_cases hx : x = 0 <;> simp [shiftCyclic,shiftSite,hx] <;> abel
    · funext x
      by_cases hx : x = 0 <;> simp [shiftCyclic,shiftSite,hx] <;> abel

theorem SliwaSeventhFacet.shiftCyclic_invariants {K : ℕ} (h : Shift K) (a : CyclicStrategy K) :
    cyclicBase (shiftCyclic h a) = cyclicBase a ∧
    cyclicOther (shiftCyclic h a) = cyclicOther a ∧
    cyclicParties (shiftCyclic h a) = cyclicParties a := by
  refine ⟨?_,?_,?_⟩
  · simp [cyclicBase,shiftCyclic,shiftSite]
    abel
  · simp [cyclicOther,shiftCyclic,shiftSite]
    abel
  · apply Prod.ext
    · simp [cyclicParties,shiftCyclic,shiftSite]
      abel
    · apply Prod.ext <;> simp [cyclicParties,shiftCyclic,shiftSite] <;> abel

theorem SliwaSeventhFacet.shift_preserves_saturation {K : ℕ} [NeZero K]
    (h : Shift K) (a : Strategy K) :
    let b := fromCyclic (shiftCyclic h (toCyclic a))
    saturationStratum (K : ℤ) (baseSum b) (otherSum b) (partySums b) ↔
      saturationStratum (K : ℤ) (baseSum a) (otherSum a) (partySums a) := by
  dsimp only
  rcases shiftCyclic_invariants h (toCyclic a) with ⟨hs,ht,hd⟩
  simp only [baseSum_as_cyclic,otherSum_as_cyclic,partySums_as_cyclic,toCyclic_fromCyclic,hs,ht,hd]

/-- The phase of a triple of single-setting characters under the exact opposite translations. -/
theorem SliwaSeventhFacet.shift_phase {K : ℕ} [NeZero K]
    (m : Settings) (p : ZMod K × ZMod K × ZMod K) (h : Shift K) (a : CyclicStrategy K) :
    let b := shiftCyclic h a
    let step (x : Fin 2) (u : ZMod K) := if x = 0 then u else -u
    cyclicChar p.1 (b.1 m.1)*cyclicChar p.2.1 (b.2.1 m.2.1)*cyclicChar p.2.2 (b.2.2 m.2.2) =
      (cyclicChar p.1 (step m.1 h.1)*cyclicChar p.2.1 (step m.2.1 h.2)*
        cyclicChar p.2.2 (step m.2.2 (-h.1-h.2))) *
      (cyclicChar p.1 (a.1 m.1)*cyclicChar p.2.1 (a.2.1 m.2.1)*cyclicChar p.2.2 (a.2.2 m.2.2)) := by
  simp only [shiftCyclic,shiftSite,cyclicChar_add]
  ring
