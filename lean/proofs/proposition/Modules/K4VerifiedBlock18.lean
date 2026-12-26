import K4BlockComposition
import K4VerifiedBlock18Front
import K4VerifiedBlock18Back

namespace Minor935K4

theorem s272 : Minor935.checkBlock sparseCert 272 8=true :=
  @join_checkBlock sparseCert 272 4 4 s272a s272b

theorem s280 : Minor935.checkBlock sparseCert 280 8=true :=
  @join_checkBlock sparseCert 280 4 4 s280a s280b

end Minor935K4
