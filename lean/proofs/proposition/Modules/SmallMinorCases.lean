import StrictSlack
import SmallMinorK2
import SmallMinorK3
import SmallMinorK4

open SliwaSeventhFacet

private theorem smallFacetFromRank {K : Nat} (hK : 2 ≤ K)
    (hminor : (2 * K - 1)^3 - 1 ≤ Module.finrank ℝ
      (LinearMap.range (deterministicEval (Subtype.val : Saturator K → Strategy K)))) :
    Module.finrank ℝ (vectorSpan ℝ (equalityFace K)) + 1 =
      Module.finrank ℝ (vectorSpan ℝ (localPolytope K)) := by
  rw [facet_iff_restriction_kernel hK]
  have hp := restriction_kernel_positive hK
  have hr := (saturationRestriction K).finrank_range_add_finrank_ker
  rw [saturationRestriction_range] at hr
  change _ + _ = Module.finrank ℝ (LinearMap.range (deterministicEval (id : Strategy K → Strategy K))) at hr
  rw [local_evaluation_dimension (by omega : 0 < K)] at hr
  have hR : Module.finrank ℝ (LinearMap.range (deterministicEval (Subtype.val : Saturator K → Strategy K))) +
      Module.finrank ℝ (LinearMap.ker (saturationRestriction K)) = (2*K-1)^3 := hr
  omega

theorem SliwaSeventhFacet.smallFacetThroughFour {K : Nat} (hK : 2 ≤ K) (h4 : K ≤ 4) :
    Module.finrank ℝ (vectorSpan ℝ (equalityFace K)) + 1 =
      Module.finrank ℝ (vectorSpan ℝ (localPolytope K)) := by
  rcases (show K = 2 ∨ K = 3 ∨ K = 4 by omega) with rfl | rfl | rfl
  · exact smallFacetFromRank (by decide) smallMinorRankK2
  · exact smallFacetFromRank (by decide) smallMinorRankK3
  · exact smallFacetFromRank (by decide) smallMinorRankK4
