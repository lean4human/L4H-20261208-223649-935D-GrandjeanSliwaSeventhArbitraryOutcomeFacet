import K4VerifiedBlock13Back

namespace Minor935K4

theorem s208a : Minor935.checkBlock sparseCert 208 4=true := by decide +kernel

theorem s208b : Minor935.checkBlock sparseCert 212 4=true := by decide +kernel


theorem sparse_through216 : Minor935.checkBlock sparseCert 0 216 = true :=
  @join_checkBlock sparseCert 0 208 8 sparse_through208
    (@join_checkBlock sparseCert 208 4 4 s208a s208b)

end Minor935K4
