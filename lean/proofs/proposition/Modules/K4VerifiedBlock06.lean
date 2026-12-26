import K4VerifiedBlock05

namespace Minor935K4

theorem s80 : Minor935.checkBlock sparseCert 80 8=true := by decide +kernel
theorem s88 : Minor935.checkBlock sparseCert 88 8=true := by decide +kernel

theorem sparse_through96 : Minor935.checkBlock sparseCert 0 96 = true :=
  @join_checkBlock sparseCert 0 80 16 sparse_through80
    (@join_checkBlock sparseCert 80 8 8 s80 s88)

end Minor935K4
