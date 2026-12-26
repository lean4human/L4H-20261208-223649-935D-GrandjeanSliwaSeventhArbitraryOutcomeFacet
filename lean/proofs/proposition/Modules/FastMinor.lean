import SmallMinorBridge
import Minor935Codes

open scoped BigOperators
open SliwaSeventhFacet

namespace Minor935Fast

private theorem siteBit_code (K : ℕ) (hK : 2≤K) (r a v : ℕ) (hv : v<2*K-1) :
    Minor935.siteBit (Minor935.decodeSite K v)
      (fun x => ⟨r/K^(a+x.val)%K,Nat.mod_lt _ (by omega)⟩) = siteCode K r a v := by
  unfold Minor935.decodeSite siteCode
  split
  · simp [Minor935.siteBit]
  · split
    · simp [Minor935.siteBit,Fin.ext_iff]
    · rw [dite_eq_left (by omega)]
      simp [Minor935.siteBit,Fin.ext_iff]

theorem bit_eq (K : ℕ) (hK : 2≤K) (r c : ℕ) :
    Minor935.columnBit (Minor935.decodeColumn K c) (Minor935.decodeStrategy K (by omega) r) =
      bit K r c := by
  simp only [Minor935.columnBit,Minor935.decodeColumn,Minor935.decodeStrategy,bit]
  have he := siteBit_code K hK r 0 (c%(2*K-1)) (Nat.mod_lt _ (by omega))
  simp only [Nat.zero_add] at he
  rw [he,
    siteBit_code K hK _ 2 _ (Nat.mod_lt _ (by omega)),
    siteBit_code K hK _ 4 _ (Nat.mod_lt _ (by omega))]

end Minor935Fast
