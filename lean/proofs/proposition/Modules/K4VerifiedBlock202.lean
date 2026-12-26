import K4VerifiedBlock140

namespace Minor935K4

private theorem witness140 : Minor935.checkBlock sparseCert 140 8 = true := by decide +kernel

private theorem sparse_through148 : Minor935.checkBlock sparseCert 0 148 = true :=
  @join_checkBlock sparseCert 0 140 8 sparse_through140 witness140

private theorem witness148 : Minor935.checkBlock sparseCert 148 8 = true := by decide +kernel

private theorem sparse_through156 : Minor935.checkBlock sparseCert 0 156 = true :=
  @join_checkBlock sparseCert 0 148 8 sparse_through148 witness148

private theorem witness156 : Minor935.checkBlock sparseCert 156 8 = true := by decide +kernel

private theorem sparse_through164 : Minor935.checkBlock sparseCert 0 164 = true :=
  @join_checkBlock sparseCert 0 156 8 sparse_through156 witness156

private theorem witness164 : Minor935.checkBlock sparseCert 164 8 = true := by decide +kernel

private theorem sparse_through172 : Minor935.checkBlock sparseCert 0 172 = true :=
  @join_checkBlock sparseCert 0 164 8 sparse_through164 witness164

private theorem witness172 : Minor935.checkBlock sparseCert 172 8 = true := by decide +kernel

private theorem sparse_through180 : Minor935.checkBlock sparseCert 0 180 = true :=
  @join_checkBlock sparseCert 0 172 8 sparse_through172 witness172

private theorem witness180 : Minor935.checkBlock sparseCert 180 8 = true := by decide +kernel

private theorem sparse_through188 : Minor935.checkBlock sparseCert 0 188 = true :=
  @join_checkBlock sparseCert 0 180 8 sparse_through180 witness180

private theorem witness188 : Minor935.checkBlock sparseCert 188 8 = true := by decide +kernel

private theorem sparse_through196 : Minor935.checkBlock sparseCert 0 196 = true :=
  @join_checkBlock sparseCert 0 188 8 sparse_through188 witness188

private theorem witness196 : Minor935.checkBlock sparseCert 196 6 = true := by decide +kernel

theorem sparse_through202 : Minor935.checkBlock sparseCert 0 202 = true :=
  @join_checkBlock sparseCert 0 196 6 sparse_through196 witness196

end Minor935K4
