import K4VerifiedBlock14Front

namespace Minor935K4

theorem s216a : Minor935.checkBlock sparseCert 216 4=true := by decide +kernel

theorem s216b : Minor935.checkBlock sparseCert 220 4=true := by decide +kernel


theorem sparse_through224 : Minor935.checkBlock sparseCert 0 224 = true :=
  @join_checkBlock sparseCert 0 216 8 sparse_through216
    (@join_checkBlock sparseCert 216 4 4 s216a s216b)

end Minor935K4
