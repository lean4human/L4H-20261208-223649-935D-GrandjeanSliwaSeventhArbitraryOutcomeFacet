import K4VerifiedBlock01

namespace Minor935K4

theorem s16 : Minor935.checkBlock sparseCert 16 8=true := by decide +kernel
theorem s24 : Minor935.checkBlock sparseCert 24 8=true := by decide +kernel

theorem sparse_through32 : Minor935.checkBlock sparseCert 0 32 = true :=
  @join_checkBlock sparseCert 0 16 16 sparse_through16
    (@join_checkBlock sparseCert 16 8 8 s16 s24)

end Minor935K4
