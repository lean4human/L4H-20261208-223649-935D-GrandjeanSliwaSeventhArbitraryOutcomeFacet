import K4VerifiedBlock13Front

namespace Minor935K4

theorem s200a : Minor935.checkBlock sparseCert 200 4=true := by decide +kernel

theorem s200b : Minor935.checkBlock sparseCert 204 4=true := by decide +kernel


theorem sparse_through208 : Minor935.checkBlock sparseCert 0 208 = true :=
  @join_checkBlock sparseCert 0 200 8 sparse_through200
    (@join_checkBlock sparseCert 200 4 4 s200a s200b)

end Minor935K4
