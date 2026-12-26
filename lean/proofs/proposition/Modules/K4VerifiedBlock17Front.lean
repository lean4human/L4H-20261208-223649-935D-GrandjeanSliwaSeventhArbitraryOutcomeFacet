import K4DistinctChecks

namespace Minor935K4

theorem s256a : Minor935.checkBlock sparseCert 256 4=true := by decide +kernel

theorem s256b : Minor935.checkBlock sparseCert 260 4=true := by decide +kernel

end Minor935K4
