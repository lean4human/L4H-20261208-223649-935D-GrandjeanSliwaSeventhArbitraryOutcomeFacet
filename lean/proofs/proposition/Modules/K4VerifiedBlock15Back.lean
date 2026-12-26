import K4VerifiedBlock15Front

namespace Minor935K4

theorem s232a : Minor935.checkBlock sparseCert 232 4=true := by decide +kernel

theorem s232b : Minor935.checkBlock sparseCert 236 4=true := by decide +kernel


theorem sparse_through240 : Minor935.checkBlock sparseCert 0 240 = true :=
  @join_checkBlock sparseCert 0 232 8 sparse_through232
    (@join_checkBlock sparseCert 232 4 4 s232a s232b)

end Minor935K4
