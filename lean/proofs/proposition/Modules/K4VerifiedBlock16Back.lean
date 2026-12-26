import K4VerifiedBlock16Front

namespace Minor935K4

theorem s248a : Minor935.checkBlock sparseCert 248 4=true := by decide +kernel

theorem s248b : Minor935.checkBlock sparseCert 252 4=true := by decide +kernel


theorem sparse_through256 : Minor935.checkBlock sparseCert 0 256 = true :=
  @join_checkBlock sparseCert 0 248 8 sparse_through248
    (@join_checkBlock sparseCert 248 4 4 s248a s248b)

end Minor935K4
