import K4VerifiedBlock09

namespace Minor935K4

theorem s144 : Minor935.checkBlock sparseCert 144 8=true := by decide +kernel
theorem s152 : Minor935.checkBlock sparseCert 152 8=true := by decide +kernel

theorem sparse_through160 : Minor935.checkBlock sparseCert 0 160 = true :=
  @join_checkBlock sparseCert 0 144 16 sparse_through144
    (@join_checkBlock sparseCert 144 8 8 s144 s152)

end Minor935K4
