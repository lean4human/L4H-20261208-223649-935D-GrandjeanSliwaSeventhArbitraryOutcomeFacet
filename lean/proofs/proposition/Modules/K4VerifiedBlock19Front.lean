import K4VerifiedBlock18Back

namespace Minor935K4

theorem s288a : Minor935.checkBlock sparseCert 288 4=true := by decide +kernel

theorem s288b : Minor935.checkBlock sparseCert 292 4=true := by decide +kernel


theorem sparse_through296 : Minor935.checkBlock sparseCert 0 296 = true :=
  @join_checkBlock sparseCert 0 288 8 sparse_through288
    (@join_checkBlock sparseCert 288 4 4 s288a s288b)

end Minor935K4
