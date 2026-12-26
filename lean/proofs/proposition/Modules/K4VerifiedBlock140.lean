import K4VerifiedBlock064

namespace Minor935K4

private theorem witness064 : Minor935.checkBlock sparseCert 64 8 = true := by decide +kernel

private theorem sparse_through72 : Minor935.checkBlock sparseCert 0 72 = true :=
  @join_checkBlock sparseCert 0 64 8 sparse_through64 witness064

private theorem witness072 : Minor935.checkBlock sparseCert 72 8 = true := by decide +kernel

private theorem sparse_through80 : Minor935.checkBlock sparseCert 0 80 = true :=
  @join_checkBlock sparseCert 0 72 8 sparse_through72 witness072

private theorem witness080 : Minor935.checkBlock sparseCert 80 8 = true := by decide +kernel

private theorem sparse_through88 : Minor935.checkBlock sparseCert 0 88 = true :=
  @join_checkBlock sparseCert 0 80 8 sparse_through80 witness080

private theorem witness088 : Minor935.checkBlock sparseCert 88 8 = true := by decide +kernel

private theorem sparse_through96 : Minor935.checkBlock sparseCert 0 96 = true :=
  @join_checkBlock sparseCert 0 88 8 sparse_through88 witness088

private theorem witness096 : Minor935.checkBlock sparseCert 96 8 = true := by decide +kernel

private theorem sparse_through104 : Minor935.checkBlock sparseCert 0 104 = true :=
  @join_checkBlock sparseCert 0 96 8 sparse_through96 witness096

private theorem witness104 : Minor935.checkBlock sparseCert 104 8 = true := by decide +kernel

private theorem sparse_through112 : Minor935.checkBlock sparseCert 0 112 = true :=
  @join_checkBlock sparseCert 0 104 8 sparse_through104 witness104

private theorem witness112 : Minor935.checkBlock sparseCert 112 8 = true := by decide +kernel

private theorem sparse_through120 : Minor935.checkBlock sparseCert 0 120 = true :=
  @join_checkBlock sparseCert 0 112 8 sparse_through112 witness112

private theorem witness120 : Minor935.checkBlock sparseCert 120 8 = true := by decide +kernel

private theorem sparse_through128 : Minor935.checkBlock sparseCert 0 128 = true :=
  @join_checkBlock sparseCert 0 120 8 sparse_through120 witness120

private theorem witness128 : Minor935.checkBlock sparseCert 128 8 = true := by decide +kernel

private theorem sparse_through136 : Minor935.checkBlock sparseCert 0 136 = true :=
  @join_checkBlock sparseCert 0 128 8 sparse_through128 witness128

private theorem witness136 : Minor935.checkBlock sparseCert 136 4 = true := by decide +kernel

theorem sparse_through140 : Minor935.checkBlock sparseCert 0 140 = true :=
  @join_checkBlock sparseCert 0 136 4 sparse_through136 witness136

end Minor935K4
