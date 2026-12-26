import K4VerifiedBlock20Back

namespace Minor935K4

theorem s320a : Minor935.checkBlock sparseCert 320 4=true := by decide +kernel

theorem s320b : Minor935.checkBlock sparseCert 324 4=true := by decide +kernel


theorem sparse_through328 : Minor935.checkBlock sparseCert 0 328 = true :=
  @join_checkBlock sparseCert 0 320 8 sparse_through320
    (@join_checkBlock sparseCert 320 4 4 s320a s320b)

end Minor935K4
