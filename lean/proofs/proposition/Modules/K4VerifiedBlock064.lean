import K4CheckData
import K4BlockComposition

namespace Minor935K4

private theorem witness000 : Minor935.checkBlock sparseCert 0 8 = true := by decide +kernel

theorem sparse_through8 : Minor935.checkBlock sparseCert 0 8 = true := witness000

private theorem witness008 : Minor935.checkBlock sparseCert 8 8 = true := by decide +kernel

private theorem sparse_through16 : Minor935.checkBlock sparseCert 0 16 = true :=
  @join_checkBlock sparseCert 0 8 8 sparse_through8 witness008

private theorem witness016 : Minor935.checkBlock sparseCert 16 8 = true := by decide +kernel

private theorem sparse_through24 : Minor935.checkBlock sparseCert 0 24 = true :=
  @join_checkBlock sparseCert 0 16 8 sparse_through16 witness016

private theorem witness024 : Minor935.checkBlock sparseCert 24 8 = true := by decide +kernel

private theorem sparse_through32 : Minor935.checkBlock sparseCert 0 32 = true :=
  @join_checkBlock sparseCert 0 24 8 sparse_through24 witness024

private theorem witness032 : Minor935.checkBlock sparseCert 32 8 = true := by decide +kernel

private theorem sparse_through40 : Minor935.checkBlock sparseCert 0 40 = true :=
  @join_checkBlock sparseCert 0 32 8 sparse_through32 witness032

private theorem witness040 : Minor935.checkBlock sparseCert 40 8 = true := by decide +kernel

private theorem sparse_through48 : Minor935.checkBlock sparseCert 0 48 = true :=
  @join_checkBlock sparseCert 0 40 8 sparse_through40 witness040

private theorem witness048 : Minor935.checkBlock sparseCert 48 8 = true := by decide +kernel

private theorem sparse_through56 : Minor935.checkBlock sparseCert 0 56 = true :=
  @join_checkBlock sparseCert 0 48 8 sparse_through48 witness048

private theorem witness056 : Minor935.checkBlock sparseCert 56 8 = true := by decide +kernel

theorem sparse_through64 : Minor935.checkBlock sparseCert 0 64 = true :=
  @join_checkBlock sparseCert 0 56 8 sparse_through56 witness056

end Minor935K4
