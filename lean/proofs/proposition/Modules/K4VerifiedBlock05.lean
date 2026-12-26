import K4VerifiedBlock04

namespace Minor935K4

theorem s64 : Minor935.checkBlock sparseCert 64 8=true := by decide +kernel
theorem s72 : Minor935.checkBlock sparseCert 72 8=true := by decide +kernel

theorem sparse_through80 : Minor935.checkBlock sparseCert 0 80 = true :=
  @join_checkBlock sparseCert 0 64 16 sparse_through64
    (@join_checkBlock sparseCert 64 8 8 s64 s72)

end Minor935K4
