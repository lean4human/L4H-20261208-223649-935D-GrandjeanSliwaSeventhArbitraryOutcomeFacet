import K4VerifiedBlock17Back

namespace Minor935K4

theorem s272a : Minor935.checkBlock sparseCert 272 4=true := by decide +kernel

theorem s272b : Minor935.checkBlock sparseCert 276 4=true := by decide +kernel


theorem sparse_through280 : Minor935.checkBlock sparseCert 0 280 = true :=
  @join_checkBlock sparseCert 0 272 8 sparse_through272
    (@join_checkBlock sparseCert 272 4 4 s272a s272b)

end Minor935K4
