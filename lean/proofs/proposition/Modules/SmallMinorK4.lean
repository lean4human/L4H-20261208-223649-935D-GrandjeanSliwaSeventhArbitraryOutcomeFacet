import K4VerifiedBlock01
import K4VerifiedBlock02
import K4VerifiedBlock03
import K4VerifiedBlock04
import K4VerifiedBlock05
import K4VerifiedBlock06
import K4VerifiedBlock07
import K4VerifiedBlock08
import K4VerifiedBlock09
import K4VerifiedBlock10
import K4VerifiedBlock11
import K4VerifiedBlock12
import K4VerifiedBlock13
import K4VerifiedBlock14
import K4VerifiedBlock15
import K4VerifiedBlock16
import K4VerifiedBlock17
import K4VerifiedBlock18
import K4VerifiedBlock19
import K4VerifiedBlock20
import K4VerifiedBlock21
import K4VerifiedBlock22
import K4ColumnChecks

open SliwaSeventhFacet Minor935K4

private theorem everySparse (i : ℕ) (hi : i<342) : sparseCert i=true := by
  by_cases h168 : i < 168
  ·
    by_cases h80 : i < 80
    ·
      by_cases h40 : i < 40
      ·
        by_cases h16 : i < 16
        ·
          by_cases h8 : i < 8
          ·
            exact Minor935.checkBlock_sound s0 (by omega) (by omega)
          ·
            exact Minor935.checkBlock_sound s8 (by omega) (by omega)
        ·
          by_cases h24 : i < 24
          ·
            exact Minor935.checkBlock_sound s16 (by omega) (by omega)
          ·
            by_cases h32 : i < 32
            ·
              exact Minor935.checkBlock_sound s24 (by omega) (by omega)
            ·
              exact Minor935.checkBlock_sound s32 (by omega) (by omega)
      ·
        by_cases h56 : i < 56
        ·
          by_cases h48 : i < 48
          ·
            exact Minor935.checkBlock_sound s40 (by omega) (by omega)
          ·
            exact Minor935.checkBlock_sound s48 (by omega) (by omega)
        ·
          by_cases h64 : i < 64
          ·
            exact Minor935.checkBlock_sound s56 (by omega) (by omega)
          ·
            by_cases h72 : i < 72
            ·
              exact Minor935.checkBlock_sound s64 (by omega) (by omega)
            ·
              exact Minor935.checkBlock_sound s72 (by omega) (by omega)
    ·
      by_cases h120 : i < 120
      ·
        by_cases h96 : i < 96
        ·
          by_cases h88 : i < 88
          ·
            exact Minor935.checkBlock_sound s80 (by omega) (by omega)
          ·
            exact Minor935.checkBlock_sound s88 (by omega) (by omega)
        ·
          by_cases h104 : i < 104
          ·
            exact Minor935.checkBlock_sound s96 (by omega) (by omega)
          ·
            by_cases h112 : i < 112
            ·
              exact Minor935.checkBlock_sound s104 (by omega) (by omega)
            ·
              exact Minor935.checkBlock_sound s112 (by omega) (by omega)
      ·
        by_cases h144 : i < 144
        ·
          by_cases h128 : i < 128
          ·
            exact Minor935.checkBlock_sound s120 (by omega) (by omega)
          ·
            by_cases h136 : i < 136
            ·
              exact Minor935.checkBlock_sound s128 (by omega) (by omega)
            ·
              exact Minor935.checkBlock_sound s136 (by omega) (by omega)
        ·
          by_cases h152 : i < 152
          ·
            exact Minor935.checkBlock_sound s144 (by omega) (by omega)
          ·
            by_cases h160 : i < 160
            ·
              exact Minor935.checkBlock_sound s152 (by omega) (by omega)
            ·
              exact Minor935.checkBlock_sound s160 (by omega) (by omega)
  ·
    by_cases h256 : i < 256
    ·
      by_cases h208 : i < 208
      ·
        by_cases h184 : i < 184
        ·
          by_cases h176 : i < 176
          ·
            exact Minor935.checkBlock_sound s168 (by omega) (by omega)
          ·
            exact Minor935.checkBlock_sound s176 (by omega) (by omega)
        ·
          by_cases h192 : i < 192
          ·
            exact Minor935.checkBlock_sound s184 (by omega) (by omega)
          ·
            by_cases h200 : i < 200
            ·
              exact Minor935.checkBlock_sound s192 (by omega) (by omega)
            ·
              exact Minor935.checkBlock_sound s200 (by omega) (by omega)
      ·
        by_cases h232 : i < 232
        ·
          by_cases h216 : i < 216
          ·
            exact Minor935.checkBlock_sound s208 (by omega) (by omega)
          ·
            by_cases h224 : i < 224
            ·
              exact Minor935.checkBlock_sound s216 (by omega) (by omega)
            ·
              exact Minor935.checkBlock_sound s224 (by omega) (by omega)
        ·
          by_cases h240 : i < 240
          ·
            exact Minor935.checkBlock_sound s232 (by omega) (by omega)
          ·
            by_cases h248 : i < 248
            ·
              exact Minor935.checkBlock_sound s240 (by omega) (by omega)
            ·
              exact Minor935.checkBlock_sound s248 (by omega) (by omega)
    ·
      by_cases h296 : i < 296
      ·
        by_cases h272 : i < 272
        ·
          by_cases h264 : i < 264
          ·
            exact Minor935.checkBlock_sound s256 (by omega) (by omega)
          ·
            exact Minor935.checkBlock_sound s264 (by omega) (by omega)
        ·
          by_cases h280 : i < 280
          ·
            exact Minor935.checkBlock_sound s272 (by omega) (by omega)
          ·
            by_cases h288 : i < 288
            ·
              exact Minor935.checkBlock_sound s280 (by omega) (by omega)
            ·
              exact Minor935.checkBlock_sound s288 (by omega) (by omega)
      ·
        by_cases h320 : i < 320
        ·
          by_cases h304 : i < 304
          ·
            exact Minor935.checkBlock_sound s296 (by omega) (by omega)
          ·
            by_cases h312 : i < 312
            ·
              exact Minor935.checkBlock_sound s304 (by omega) (by omega)
            ·
              exact Minor935.checkBlock_sound s312 (by omega) (by omega)
        ·
          by_cases h328 : i < 328
          ·
            exact Minor935.checkBlock_sound s320 (by omega) (by omega)
          ·
            by_cases h336 : i < 336
            ·
              exact Minor935.checkBlock_sound s328 (by omega) (by omega)
            ·
              exact Minor935.checkBlock_sound s336 (by omega) (by omega)

theorem SliwaSeventhFacet.smallMinorRankK4 :
    342 ≤ Module.finrank ℝ (LinearMap.range (deterministicEval (Subtype.val : Saturator 4 → Strategy 4))) := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  refine Minor935.rankLower (K := 4) (n := 342) (p := 13) (by decide)
    rowsData colsData witnessData ?_ (sparseCert_blocks ?_ ?_ everySparse)
  · intro i hi
    exact Minor935.checkBlock_sound saturation_all (Nat.zero_le _) (by omega)
  · intro i hi
    exact Minor935.checkBlock_sound inverse_all (Nat.zero_le _) (by omega)
  · intro i hi
    exact Minor935.checkBlock_sound back_all (Nat.zero_le _) (by omega)
