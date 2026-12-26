import K4VerifiedBlock256

namespace Minor935K4

private theorem witness256 : Minor935.checkBlock sparseCert 256 8 = true := by decide +kernel

private theorem sparse_through264 : Minor935.checkBlock sparseCert 0 264 = true :=
  @join_checkBlock sparseCert 0 256 8 sparse_through256 witness256

private theorem witness264 : Minor935.checkBlock sparseCert 264 8 = true := by decide +kernel

private theorem sparse_through272 : Minor935.checkBlock sparseCert 0 272 = true :=
  @join_checkBlock sparseCert 0 264 8 sparse_through264 witness264

private theorem witness272 : Minor935.checkBlock sparseCert 272 8 = true := by decide +kernel

private theorem sparse_through280 : Minor935.checkBlock sparseCert 0 280 = true :=
  @join_checkBlock sparseCert 0 272 8 sparse_through272 witness272

private theorem witness280 : Minor935.checkBlock sparseCert 280 8 = true := by decide +kernel

private theorem sparse_through288 : Minor935.checkBlock sparseCert 0 288 = true :=
  @join_checkBlock sparseCert 0 280 8 sparse_through280 witness280

private theorem witness288 : Minor935.checkBlock sparseCert 288 8 = true := by decide +kernel

private theorem sparse_through296 : Minor935.checkBlock sparseCert 0 296 = true :=
  @join_checkBlock sparseCert 0 288 8 sparse_through288 witness288

private theorem witness296 : Minor935.checkBlock sparseCert 296 8 = true := by decide +kernel

theorem sparse_through304 : Minor935.checkBlock sparseCert 0 304 = true :=
  @join_checkBlock sparseCert 0 296 8 sparse_through296 witness296

end Minor935K4
