import K4VerifiedBlock202

namespace Minor935K4

private theorem witness202 : Minor935.checkBlock sparseCert 202 8 = true := by decide +kernel

private theorem sparse_through210 : Minor935.checkBlock sparseCert 0 210 = true :=
  @join_checkBlock sparseCert 0 202 8 sparse_through202 witness202

private theorem witness210 : Minor935.checkBlock sparseCert 210 8 = true := by decide +kernel

private theorem sparse_through218 : Minor935.checkBlock sparseCert 0 218 = true :=
  @join_checkBlock sparseCert 0 210 8 sparse_through210 witness210

private theorem witness218 : Minor935.checkBlock sparseCert 218 8 = true := by decide +kernel

private theorem sparse_through226 : Minor935.checkBlock sparseCert 0 226 = true :=
  @join_checkBlock sparseCert 0 218 8 sparse_through218 witness218

private theorem witness226 : Minor935.checkBlock sparseCert 226 8 = true := by decide +kernel

private theorem sparse_through234 : Minor935.checkBlock sparseCert 0 234 = true :=
  @join_checkBlock sparseCert 0 226 8 sparse_through226 witness226

private theorem witness234 : Minor935.checkBlock sparseCert 234 8 = true := by decide +kernel

private theorem sparse_through242 : Minor935.checkBlock sparseCert 0 242 = true :=
  @join_checkBlock sparseCert 0 234 8 sparse_through234 witness234

private theorem witness242 : Minor935.checkBlock sparseCert 242 8 = true := by decide +kernel

private theorem sparse_through250 : Minor935.checkBlock sparseCert 0 250 = true :=
  @join_checkBlock sparseCert 0 242 8 sparse_through242 witness242

private theorem witness250 : Minor935.checkBlock sparseCert 250 6 = true := by decide +kernel

theorem sparse_through256 : Minor935.checkBlock sparseCert 0 256 = true :=
  @join_checkBlock sparseCert 0 250 6 sparse_through250 witness250

end Minor935K4
