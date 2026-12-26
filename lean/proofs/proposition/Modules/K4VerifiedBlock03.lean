import K4VerifiedBlock02

namespace Minor935K4

theorem s32 : Minor935.checkBlock sparseCert 32 8=true := by decide +kernel
theorem s40 : Minor935.checkBlock sparseCert 40 8=true := by decide +kernel

theorem sparse_through48 : Minor935.checkBlock sparseCert 0 48 = true :=
  @join_checkBlock sparseCert 0 32 16 sparse_through32
    (@join_checkBlock sparseCert 32 8 8 s32 s40)

end Minor935K4
