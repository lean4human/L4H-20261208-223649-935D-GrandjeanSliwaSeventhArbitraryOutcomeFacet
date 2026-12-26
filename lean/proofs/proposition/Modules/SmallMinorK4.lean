import K4DistinctChecks
import K4VerifiedBlock22Front
import K4ColumnChecks

open SliwaSeventhFacet Minor935K4

theorem SliwaSeventhFacet.smallMinorRankK4 :
    342 ≤ Module.finrank ℝ (LinearMap.range (deterministicEval (Subtype.val : Saturator 4 → Strategy 4))) := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  refine Minor935.rankLower (K := 4) (n := 342) (p := 13) (by decide)
    rowsData colsData witnessData ?_ (sparseCert_blocks ?_ ?_ (fun i hi =>
      Minor935.checkBlock_sound sparse_through342 (Nat.zero_le i) (by simpa using hi)))
  · intro i hi
    apply fastSaturator_sound
    exact Minor935.checkBlock_sound saturation_all (Nat.zero_le _) (by omega)
  · intro i hi
    exact Minor935.checkBlock_sound inverse_all (Nat.zero_le _) (by omega)
  · intro i hi
    exact Minor935.checkBlock_sound back_all (Nat.zero_le _) (by omega)
