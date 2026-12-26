import Target
import LargeFacet
import SmallMinorCases

theorem wishpool_solution : wishpool_target_prop := by
  intro K hK
  by_cases h4 : K ≤ 4
  · exact SliwaSeventhFacet.smallFacetThroughFour hK h4
  · exact SliwaSeventhFacet.facet_large_K (by omega)
