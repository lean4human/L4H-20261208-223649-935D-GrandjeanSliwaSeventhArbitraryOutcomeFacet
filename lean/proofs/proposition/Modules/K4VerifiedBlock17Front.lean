import K4VerifiedBlock16Back

namespace Minor935K4

theorem s256a : Minor935.checkBlock sparseCert 256 4=true := by decide +kernel

theorem s256b : Minor935.checkBlock sparseCert 260 4=true := by decide +kernel


theorem sparse_through264 : Minor935.checkBlock sparseCert 0 264 = true :=
  @join_checkBlock sparseCert 0 256 8 sparse_through256
    (@join_checkBlock sparseCert 256 4 4 s256a s256b)

end Minor935K4
