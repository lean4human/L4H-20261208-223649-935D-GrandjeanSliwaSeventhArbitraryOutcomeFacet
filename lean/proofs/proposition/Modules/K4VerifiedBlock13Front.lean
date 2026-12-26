import K4VerifiedBlock12Back

namespace Minor935K4

theorem s192a : Minor935.checkBlock sparseCert 192 4=true := by decide +kernel

theorem s192b : Minor935.checkBlock sparseCert 196 4=true := by decide +kernel


theorem sparse_through200 : Minor935.checkBlock sparseCert 0 200 = true :=
  @join_checkBlock sparseCert 0 192 8 sparse_through192
    (@join_checkBlock sparseCert 192 4 4 s192a s192b)

end Minor935K4
