import K4BlockComposition
import K4VerifiedBlock19Front
import K4VerifiedBlock19Back

namespace Minor935K4

theorem s288 : Minor935.checkBlock sparseCert 288 8=true :=
  @join_checkBlock sparseCert 288 4 4 s288a s288b

theorem s296 : Minor935.checkBlock sparseCert 296 8=true :=
  @join_checkBlock sparseCert 296 4 4 s296a s296b

end Minor935K4
