import K4VerifiedBlock304

namespace Minor935K4

private theorem witness304 : Minor935.checkBlock sparseCert 304 8 = true := by decide +kernel

private theorem sparse_through312 : Minor935.checkBlock sparseCert 0 312 = true :=
  @join_checkBlock sparseCert 0 304 8 sparse_through304 witness304

private theorem witness312 : Minor935.checkBlock sparseCert 312 8 = true := by decide +kernel

private theorem sparse_through320 : Minor935.checkBlock sparseCert 0 320 = true :=
  @join_checkBlock sparseCert 0 312 8 sparse_through312 witness312

private theorem witness320 : Minor935.checkBlock sparseCert 320 8 = true := by decide +kernel

private theorem sparse_through328 : Minor935.checkBlock sparseCert 0 328 = true :=
  @join_checkBlock sparseCert 0 320 8 sparse_through320 witness320

private theorem witness328 : Minor935.checkBlock sparseCert 328 8 = true := by decide +kernel

private theorem sparse_through336 : Minor935.checkBlock sparseCert 0 336 = true :=
  @join_checkBlock sparseCert 0 328 8 sparse_through328 witness328

private theorem witness336 : Minor935.checkBlock sparseCert 336 6 = true := by decide +kernel

theorem sparse_through342 : Minor935.checkBlock sparseCert 0 342 = true :=
  @join_checkBlock sparseCert 0 336 6 sparse_through336 witness336

end Minor935K4
