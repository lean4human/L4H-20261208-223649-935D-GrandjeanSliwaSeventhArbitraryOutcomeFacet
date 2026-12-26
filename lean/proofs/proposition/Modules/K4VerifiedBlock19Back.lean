import K4VerifiedBlock19Front

namespace Minor935K4

theorem s296a : Minor935.checkBlock sparseCert 296 4=true := by decide +kernel

theorem s296b : Minor935.checkBlock sparseCert 300 4=true := by decide +kernel


theorem sparse_through304 : Minor935.checkBlock sparseCert 0 304 = true :=
  @join_checkBlock sparseCert 0 296 8 sparse_through296
    (@join_checkBlock sparseCert 296 4 4 s296a s296b)

end Minor935K4
