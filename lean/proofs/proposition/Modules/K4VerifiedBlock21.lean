import K4BlockComposition
import K4VerifiedBlock21Front
import K4VerifiedBlock21Back

namespace Minor935K4

theorem s320 : Minor935.checkBlock sparseCert 320 8=true :=
  @join_checkBlock sparseCert 320 4 4 s320a s320b

theorem s328 : Minor935.checkBlock sparseCert 328 8=true :=
  @join_checkBlock sparseCert 328 4 4 s328a s328b

end Minor935K4
