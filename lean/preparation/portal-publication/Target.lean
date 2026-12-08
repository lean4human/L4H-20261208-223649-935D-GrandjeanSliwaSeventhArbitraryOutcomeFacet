import Mathlib.Analysis.Convex.Hull
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Dimension.Finite

open scoped BigOperators

abbrev SliwaSeventhFacet.Settings := Fin 2 × Fin 2 × Fin 2
abbrev SliwaSeventhFacet.Outcomes (K : ℕ) := Fin K × Fin K × Fin K
abbrev SliwaSeventhFacet.Strategy (K : ℕ) := (Fin 2 → Fin K) × (Fin 2 → Fin K) × (Fin 2 → Fin K)
abbrev SliwaSeventhFacet.Behavior (K : ℕ) := Settings → Outcomes K → ℝ

/-- The probability table of a deterministic strategy. -/
def SliwaSeventhFacet.vertex {K : ℕ} (s : Strategy K) (m : Settings) (o : Outcomes K) : ℝ :=
  if s.1 m.1 = o.1 ∧ s.2.1 m.2.1 = o.2.1 ∧ s.2.2 m.2.2 = o.2.2 then 1 else 0

def SliwaSeventhFacet.localPolytope (K : ℕ) : Set (Behavior K) :=
  convexHull ℝ (Set.range (vertex (K := K)))

/-- Equation (2) for a bracket with settings `m` and outcome expression `f`. -/
noncomputable def SliwaSeventhFacet.bracket {K : ℕ} (p : Behavior K) (m : Settings)
    (f : ℤ → ℤ → ℤ → ℤ) : ℝ :=
  ∑ o : Outcomes K, ((f (o.1 : ℤ) (o.2.1 : ℤ) (o.2.2 : ℤ) % (K : ℤ) : ℤ) : ℝ) * p m o

/-- The left-hand side of (B1), with all party permutations included. Paper settings 1 and 2
are indexed by 0 and 1. -/
noncomputable def SliwaSeventhFacet.bellValue {K : ℕ} (p : Behavior K) : ℝ :=
  2 * bracket p (0, 0, 0) (fun a b c => a + b + c) +
  2 * bracket p (0, 0, 0) (fun a b c => -a - b - c - 1) +
  bracket p (0, 0, 0) (fun a b c => -a - b - c) +
  3 * bracket p (1, 1, 1) (fun a b c => -a - b - c - 1) +
  bracket p (1, 1, 1) (fun a b c => a + b + c - 1) +
  bracket p (1, 1, 1) (fun a b c => a + b + c) +
  bracket p (1, 0, 0) (fun a b c => -a + b + c) +
  bracket p (0, 1, 0) (fun a b c => a - b + c) +
  bracket p (0, 0, 1) (fun a b c => a + b - c) +
  bracket p (0, 1, 1) (fun a b c => -a + b + c) +
  bracket p (1, 0, 1) (fun a b c => a - b + c) +
  bracket p (1, 1, 0) (fun a b c => a + b - c)

noncomputable def SliwaSeventhFacet.equalityFace (K : ℕ) : Set (Behavior K) :=
  {p ∈ localPolytope K | bellValue p = 6 * ((K : ℝ) - 1)}

/-- The facet clause of Grandjean et al., Appendix B, for the equality face of (B1). -/
def wishpool_target_prop : Prop :=
  ∀ K : ℕ, 2 ≤ K →
    Module.finrank ℝ (vectorSpan ℝ (SliwaSeventhFacet.equalityFace K)) + 1 =
      Module.finrank ℝ (vectorSpan ℝ (SliwaSeventhFacet.localPolytope K))
