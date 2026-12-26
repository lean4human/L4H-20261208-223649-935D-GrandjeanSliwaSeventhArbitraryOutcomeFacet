import SmallMinorBridge

open SliwaSeventhFacet

private def rowsData : Array Nat := List.toArray [0, 2, 6, 7, 8, 9, 13, 15, 18, 19, 22, 23, 24, 25, 28, 32, 33, 36, 37, 42, 43, 46, 49, 51, 58, 60]

private def colsData : Array Nat := List.toArray [0, 2, 3, 1, 6, 4, 5, 7, 9, 8, 12, 10, 11, 13, 14, 18, 16, 19, 21, 20, 22, 23, 15, 24, 17, 25]

private def witnessData : Array Minor935.Step := List.toArray [
  ⟨[], 1, []⟩,
  ⟨[(0, 4)], 1, []⟩,
  ⟨[(0, 4), (1, 4)], 1, [(6, 1)]⟩,
  ⟨[(0, 4), (1, 4), (2, 4)], 1, [(5, 1)]⟩,
  ⟨[(0, 4)], 1, []⟩,
  ⟨[(0, 4), (3, 4), (4, 4)], 4, [(7, 4)]⟩,
  ⟨[(0, 4), (2, 4), (3, 4), (4, 4)], 4, [(7, 4)]⟩,
  ⟨[(0, 4), (1, 4), (2, 4), (3, 4), (4, 4)], 1, [(9, 1)]⟩,
  ⟨[(0, 4), (1, 4)], 1, [(12, 1)]⟩,
  ⟨[(0, 4), (1, 4), (3, 4), (5, 1), (7, 1), (8, 4)], 1, [(11, 1)]⟩,
  ⟨[(0, 4), (1, 4), (2, 4), (8, 4)], 1, [(14, 1)]⟩,
  ⟨[(0, 4), (1, 4), (2, 4), (3, 4), (8, 4), (10, 4)], 1, [(13, 1)]⟩,
  ⟨[(0, 4), (4, 4), (8, 4)], 4, [(22, 4)]⟩,
  ⟨[(0, 4), (3, 4), (4, 4), (5, 1), (8, 4), (11, 4), (12, 1)], 4, [(16, 4)]⟩,
  ⟨[(0, 4), (2, 4), (4, 4), (6, 1), (7, 1), (8, 4), (9, 4), (10, 4), (11, 1), (12, 1), (13, 4)], 4, [(16, 4)]⟩,
  ⟨[(0, 4)], 1, []⟩,
  ⟨[(0, 4), (3, 4), (5, 1), (7, 1), (9, 4), (11, 1), (13, 4), (15, 4)], 1, [(17, 1)]⟩,
  ⟨[(0, 4), (2, 4), (6, 1), (7, 1), (9, 4), (11, 1), (13, 4), (15, 4), (16, 4)], 4, [(18, 4)]⟩,
  ⟨[(0, 4), (2, 4), (3, 4), (6, 1), (7, 1), (9, 4), (11, 1), (13, 4), (15, 4), (16, 4)], 1, [(20, 1)]⟩,
  ⟨[(0, 4), (1, 4), (4, 4), (9, 4), (11, 1), (13, 4), (15, 4), (16, 4), (17, 1), (18, 1)], 1, [(20, 1), (23, 1)]⟩,
  ⟨[(0, 4), (1, 4), (3, 4), (4, 4), (5, 1), (9, 4), (11, 1), (13, 4), (15, 4), (16, 4), (19, 4)], 4, [(25, 4)]⟩,
  ⟨[(0, 4), (1, 4), (2, 4), (4, 4), (9, 4), (11, 1), (13, 4), (15, 4), (16, 4), (17, 1), (19, 4), (20, 1)], 1, [(25, 4)]⟩,
  ⟨[(0, 4), (3, 4), (5, 1), (7, 1), (8, 4), (9, 4), (12, 1), (15, 4), (17, 4), (18, 4), (20, 1)], 4, [(25, 1)]⟩,
  ⟨[(0, 4), (1, 4), (3, 4), (5, 1), (7, 1), (8, 4), (9, 4), (15, 4), (17, 4), (18, 4), (19, 4), (20, 2)], 4, [(25, 2)]⟩,
  ⟨[(0, 4), (1, 4), (4, 4), (8, 4), (9, 4), (11, 1), (13, 4), (15, 4), (16, 4), (17, 1), (18, 1), (19, 4), (22, 4)], 1, [(25, 4)]⟩,
  ⟨[(0, 4), (2, 4), (4, 4), (6, 1), (7, 1), (8, 4), (9, 4), (10, 4), (11, 1), (12, 1), (13, 4), (14, 1), (15, 4), (18, 4), (20, 1), (23, 4)], 3, []⟩
]

private def cert (i : Nat) : Bool :=
  Minor935.checkRow 5 (Minor935.inputRow 2 (by decide) 26 rowsData colsData) witnessData i

private def rowCert (i : Nat) : Bool :=
  Minor935.checkSaturator 2 (by decide) rowsData i

private theorem e0 : Minor935.checkBlock cert 0 8 = true := by decide +kernel
private theorem s0 : Minor935.checkBlock rowCert 0 8 = true := by decide +kernel
private theorem e8 : Minor935.checkBlock cert 8 8 = true := by decide +kernel
private theorem s8 : Minor935.checkBlock rowCert 8 8 = true := by decide +kernel
private theorem e16 : Minor935.checkBlock cert 16 8 = true := by decide +kernel
private theorem s16 : Minor935.checkBlock rowCert 16 8 = true := by decide +kernel
private theorem e24 : Minor935.checkBlock cert 24 2 = true := by decide +kernel
private theorem s24 : Minor935.checkBlock rowCert 24 2 = true := by decide +kernel

private theorem everyStep (i : Nat) (hi : i < 26) : cert i = true := by
  by_cases h16 : i < 16
  · by_cases h8 : i < 8
    · exact Minor935.checkBlock_sound e0 (by omega) (by omega)
    · exact Minor935.checkBlock_sound e8 (by omega) (by omega)
  · by_cases h24 : i < 24
    · exact Minor935.checkBlock_sound e16 (by omega) (by omega)
    · exact Minor935.checkBlock_sound e24 (by omega) (by omega)

private theorem everyRow (i : Nat) (hi : i < 26) : rowCert i = true := by
  by_cases h16 : i < 16
  · by_cases h8 : i < 8
    · exact Minor935.checkBlock_sound s0 (by omega) (by omega)
    · exact Minor935.checkBlock_sound s8 (by omega) (by omega)
  · by_cases h24 : i < 24
    · exact Minor935.checkBlock_sound s16 (by omega) (by omega)
    · exact Minor935.checkBlock_sound s24 (by omega) (by omega)

theorem SliwaSeventhFacet.smallMinorRankK2 :
    26 ≤ Module.finrank ℝ (LinearMap.range (deterministicEval (Subtype.val : Saturator 2 → Strategy 2))) := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact Minor935.rankLower (K := 2) (n := 26) (p := 5) (by decide)
    rowsData colsData witnessData everyRow everyStep
