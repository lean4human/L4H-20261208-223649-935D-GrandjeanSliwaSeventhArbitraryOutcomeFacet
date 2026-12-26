import K4VerifiedBlock19Back

namespace Minor935K4

theorem s304a : Minor935.checkBlock sparseCert 304 4=true := by decide +kernel

theorem s304b : Minor935.checkBlock sparseCert 308 4=true := by decide +kernel


theorem sparse_through312 : Minor935.checkBlock sparseCert 0 312 = true :=
  @join_checkBlock sparseCert 0 304 8 sparse_through304
    (@join_checkBlock sparseCert 304 4 4 s304a s304b)

end Minor935K4
