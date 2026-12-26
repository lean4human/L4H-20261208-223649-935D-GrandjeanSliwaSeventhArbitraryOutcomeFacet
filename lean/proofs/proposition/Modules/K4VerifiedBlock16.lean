import K4BlockComposition
import K4VerifiedBlock16Front
import K4VerifiedBlock16Back

namespace Minor935K4

theorem s240 : Minor935.checkBlock sparseCert 240 8=true :=
  @join_checkBlock sparseCert 240 4 4 s240a s240b

theorem s248 : Minor935.checkBlock sparseCert 248 8=true :=
  @join_checkBlock sparseCert 248 4 4 s248a s248b

end Minor935K4
