import K4BlockComposition
import K4VerifiedBlock14Front
import K4VerifiedBlock14Back

namespace Minor935K4

theorem s208 : Minor935.checkBlock sparseCert 208 8=true :=
  @join_checkBlock sparseCert 208 4 4 s208a s208b

theorem s216 : Minor935.checkBlock sparseCert 216 8=true :=
  @join_checkBlock sparseCert 216 4 4 s216a s216b

end Minor935K4
