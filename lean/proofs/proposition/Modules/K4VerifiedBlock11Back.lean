import K4VerifiedBlock11Front

namespace Minor935K4

theorem s168a : Minor935.checkBlock sparseCert 168 4=true := by decide +kernel

theorem s168b : Minor935.checkBlock sparseCert 172 4=true := by decide +kernel


theorem sparse_through176 : Minor935.checkBlock sparseCert 0 176 = true :=
  @join_checkBlock sparseCert 0 168 8 sparse_through168
    (@join_checkBlock sparseCert 168 4 4 s168a s168b)

end Minor935K4
