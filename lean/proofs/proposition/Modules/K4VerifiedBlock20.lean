import K4BlockComposition
import K4VerifiedBlock20Front
import K4VerifiedBlock20Back

namespace Minor935K4

theorem s304 : Minor935.checkBlock sparseCert 304 8=true :=
  @join_checkBlock sparseCert 304 4 4 s304a s304b

theorem s312 : Minor935.checkBlock sparseCert 312 8=true :=
  @join_checkBlock sparseCert 312 4 4 s312a s312b

end Minor935K4
