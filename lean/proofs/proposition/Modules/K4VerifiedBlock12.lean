import K4BlockComposition
import K4VerifiedBlock12Front
import K4VerifiedBlock12Back

namespace Minor935K4

theorem s176 : Minor935.checkBlock sparseCert 176 8=true :=
  @join_checkBlock sparseCert 176 4 4 s176a s176b

theorem s184 : Minor935.checkBlock sparseCert 184 8=true :=
  @join_checkBlock sparseCert 184 4 4 s184a s184b

end Minor935K4
