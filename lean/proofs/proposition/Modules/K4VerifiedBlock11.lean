import K4BlockComposition
import K4VerifiedBlock11Front
import K4VerifiedBlock11Back

namespace Minor935K4

theorem s160 : Minor935.checkBlock sparseCert 160 8=true :=
  @join_checkBlock sparseCert 160 4 4 s160a s160b

theorem s168 : Minor935.checkBlock sparseCert 168 8=true :=
  @join_checkBlock sparseCert 168 4 4 s168a s168b

end Minor935K4
