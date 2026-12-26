import K4VerifiedBlock21Back

namespace Minor935K4

theorem s336a : Minor935.checkBlock sparseCert 336 3=true := by decide +kernel

theorem s336b : Minor935.checkBlock sparseCert 339 3=true := by decide +kernel


theorem sparse_through342 : Minor935.checkBlock sparseCert 0 342 = true :=
  @join_checkBlock sparseCert 0 336 6 sparse_through336
    (@join_checkBlock sparseCert 336 3 3 s336a s336b)

end Minor935K4
