import K4VerifiedBlock08

namespace Minor935K4

theorem s128 : Minor935.checkBlock sparseCert 128 8=true := by decide +kernel
theorem s136 : Minor935.checkBlock sparseCert 136 8=true := by decide +kernel

theorem sparse_through144 : Minor935.checkBlock sparseCert 0 144 = true :=
  @join_checkBlock sparseCert 0 128 16 sparse_through128
    (@join_checkBlock sparseCert 128 8 8 s128 s136)

end Minor935K4
