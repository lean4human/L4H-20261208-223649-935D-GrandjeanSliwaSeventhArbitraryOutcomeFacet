import K4VerifiedBlock07

namespace Minor935K4

theorem s112 : Minor935.checkBlock sparseCert 112 8=true := by decide +kernel
theorem s120 : Minor935.checkBlock sparseCert 120 8=true := by decide +kernel

theorem sparse_through128 : Minor935.checkBlock sparseCert 0 128 = true :=
  @join_checkBlock sparseCert 0 112 16 sparse_through112
    (@join_checkBlock sparseCert 112 8 8 s112 s120)

end Minor935K4
