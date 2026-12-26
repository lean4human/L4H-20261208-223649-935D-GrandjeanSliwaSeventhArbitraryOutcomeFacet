import K4BlockComposition
import K4VerifiedBlock13Front
import K4VerifiedBlock13Back

namespace Minor935K4

theorem s192 : Minor935.checkBlock sparseCert 192 8=true :=
  @join_checkBlock sparseCert 192 4 4 s192a s192b

theorem s200 : Minor935.checkBlock sparseCert 200 8=true :=
  @join_checkBlock sparseCert 200 4 4 s200a s200b

end Minor935K4
