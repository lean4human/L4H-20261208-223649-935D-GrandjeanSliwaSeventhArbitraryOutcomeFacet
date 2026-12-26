import K4VerifiedBlock20Front

namespace Minor935K4

theorem s312a : Minor935.checkBlock sparseCert 312 4=true := by decide +kernel

theorem s312b : Minor935.checkBlock sparseCert 316 4=true := by decide +kernel


theorem sparse_through320 : Minor935.checkBlock sparseCert 0 320 = true :=
  @join_checkBlock sparseCert 0 312 8 sparse_through312
    (@join_checkBlock sparseCert 312 4 4 s312a s312b)

end Minor935K4
