import K4VerifiedBlock10

namespace Minor935K4

theorem s160a : Minor935.checkBlock sparseCert 160 4=true := by decide +kernel

theorem s160b : Minor935.checkBlock sparseCert 164 4=true := by decide +kernel


theorem sparse_through168 : Minor935.checkBlock sparseCert 0 168 = true :=
  @join_checkBlock sparseCert 0 160 8 sparse_through160
    (@join_checkBlock sparseCert 160 4 4 s160a s160b)

end Minor935K4
