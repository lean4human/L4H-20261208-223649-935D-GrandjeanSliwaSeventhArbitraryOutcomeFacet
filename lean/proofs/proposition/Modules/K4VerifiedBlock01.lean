import K4CheckData
import K4BlockComposition

namespace Minor935K4

theorem s0 : Minor935.checkBlock sparseCert 0 8=true := by decide +kernel
theorem s8 : Minor935.checkBlock sparseCert 8 8=true := by decide +kernel

theorem sparse_through16 : Minor935.checkBlock sparseCert 0 16 = true :=
  (@join_checkBlock sparseCert 0 8 8 s0 s8)

end Minor935K4
