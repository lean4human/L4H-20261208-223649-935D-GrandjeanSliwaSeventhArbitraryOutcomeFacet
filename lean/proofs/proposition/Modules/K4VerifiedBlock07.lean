import K4VerifiedBlock06

namespace Minor935K4

theorem s96 : Minor935.checkBlock sparseCert 96 8=true := by decide +kernel
theorem s104 : Minor935.checkBlock sparseCert 104 8=true := by decide +kernel

theorem sparse_through112 : Minor935.checkBlock sparseCert 0 112 = true :=
  @join_checkBlock sparseCert 0 96 16 sparse_through96
    (@join_checkBlock sparseCert 96 8 8 s96 s104)

end Minor935K4
