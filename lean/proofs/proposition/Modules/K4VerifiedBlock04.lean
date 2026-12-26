import K4VerifiedBlock03

namespace Minor935K4

theorem s48 : Minor935.checkBlock sparseCert 48 8=true := by decide +kernel
theorem s56 : Minor935.checkBlock sparseCert 56 8=true := by decide +kernel

theorem sparse_through64 : Minor935.checkBlock sparseCert 0 64 = true :=
  @join_checkBlock sparseCert 0 48 16 sparse_through48
    (@join_checkBlock sparseCert 48 8 8 s48 s56)

end Minor935K4
