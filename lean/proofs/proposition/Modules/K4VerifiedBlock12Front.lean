import K4VerifiedBlock11Back

namespace Minor935K4

theorem s176a : Minor935.checkBlock sparseCert 176 4=true := by decide +kernel

theorem s176b : Minor935.checkBlock sparseCert 180 4=true := by decide +kernel


theorem sparse_through184 : Minor935.checkBlock sparseCert 0 184 = true :=
  @join_checkBlock sparseCert 0 176 8 sparse_through176
    (@join_checkBlock sparseCert 176 4 4 s176a s176b)

end Minor935K4
