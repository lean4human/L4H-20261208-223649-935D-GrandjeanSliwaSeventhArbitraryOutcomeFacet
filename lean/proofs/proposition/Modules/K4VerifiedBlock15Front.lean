import K4VerifiedBlock14Back

namespace Minor935K4

theorem s224a : Minor935.checkBlock sparseCert 224 4=true := by decide +kernel

theorem s224b : Minor935.checkBlock sparseCert 228 4=true := by decide +kernel


theorem sparse_through232 : Minor935.checkBlock sparseCert 0 232 = true :=
  @join_checkBlock sparseCert 0 224 8 sparse_through224
    (@join_checkBlock sparseCert 224 4 4 s224a s224b)

end Minor935K4
