import K4VerifiedBlock18Front

namespace Minor935K4

theorem s280a : Minor935.checkBlock sparseCert 280 4=true := by decide +kernel

theorem s280b : Minor935.checkBlock sparseCert 284 4=true := by decide +kernel


theorem sparse_through288 : Minor935.checkBlock sparseCert 0 288 = true :=
  @join_checkBlock sparseCert 0 280 8 sparse_through280
    (@join_checkBlock sparseCert 280 4 4 s280a s280b)

end Minor935K4
