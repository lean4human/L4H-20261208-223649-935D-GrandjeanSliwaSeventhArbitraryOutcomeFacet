import K4BlockComposition
import K4VerifiedBlock15Front
import K4VerifiedBlock15Back

namespace Minor935K4

theorem s224 : Minor935.checkBlock sparseCert 224 8=true :=
  @join_checkBlock sparseCert 224 4 4 s224a s224b

theorem s232 : Minor935.checkBlock sparseCert 232 8=true :=
  @join_checkBlock sparseCert 232 4 4 s232a s232b

end Minor935K4
