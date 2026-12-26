import K4VerifiedBlock15Back

namespace Minor935K4

theorem s240a : Minor935.checkBlock sparseCert 240 4=true := by decide +kernel

theorem s240b : Minor935.checkBlock sparseCert 244 4=true := by decide +kernel


theorem sparse_through248 : Minor935.checkBlock sparseCert 0 248 = true :=
  @join_checkBlock sparseCert 0 240 8 sparse_through240
    (@join_checkBlock sparseCert 240 4 4 s240a s240b)

end Minor935K4
