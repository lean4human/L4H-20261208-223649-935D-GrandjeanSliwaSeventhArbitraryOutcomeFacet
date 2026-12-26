import K4VerifiedBlock21Front

namespace Minor935K4

theorem s328a : Minor935.checkBlock sparseCert 328 4=true := by decide +kernel

theorem s328b : Minor935.checkBlock sparseCert 332 4=true := by decide +kernel


theorem sparse_through336 : Minor935.checkBlock sparseCert 0 336 = true :=
  @join_checkBlock sparseCert 0 328 8 sparse_through328
    (@join_checkBlock sparseCert 328 4 4 s328a s328b)

end Minor935K4
