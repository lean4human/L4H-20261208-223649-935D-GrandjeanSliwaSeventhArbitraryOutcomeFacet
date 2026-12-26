import K4BlockComposition
import K4VerifiedBlock17Front
import K4VerifiedBlock17Back

namespace Minor935K4

theorem s256 : Minor935.checkBlock sparseCert 256 8=true :=
  @join_checkBlock sparseCert 256 4 4 s256a s256b

theorem s264 : Minor935.checkBlock sparseCert 264 8=true :=
  @join_checkBlock sparseCert 264 4 4 s264a s264b

end Minor935K4
