import K4VerifiedBlock12Front

namespace Minor935K4

theorem s184a : Minor935.checkBlock sparseCert 184 4=true := by decide +kernel

theorem s184b : Minor935.checkBlock sparseCert 188 4=true := by decide +kernel


theorem sparse_through192 : Minor935.checkBlock sparseCert 0 192 = true :=
  @join_checkBlock sparseCert 0 184 8 sparse_through184
    (@join_checkBlock sparseCert 184 4 4 s184a s184b)

end Minor935K4
