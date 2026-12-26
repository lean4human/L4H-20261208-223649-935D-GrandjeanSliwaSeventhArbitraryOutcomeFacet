import K4VerifiedBlock17Front

namespace Minor935K4

theorem s264a : Minor935.checkBlock sparseCert 264 4=true := by decide +kernel

theorem s264b : Minor935.checkBlock sparseCert 268 4=true := by decide +kernel


theorem sparse_through272 : Minor935.checkBlock sparseCert 0 272 = true :=
  @join_checkBlock sparseCert 0 264 8 sparse_through264
    (@join_checkBlock sparseCert 264 4 4 s264a s264b)

end Minor935K4
