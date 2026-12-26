import K4DistinctChecks
open Minor935K4
theorem near_end : Minor935.checkBlock sparseCert 330 4=true := by decide +kernel
theorem inverse_all : Minor935.checkBlock checkInv 0 343=true := by decide +kernel
theorem back_all : Minor935.checkBlock checkBack 0 342=true := by decide +kernel
theorem saturation_all : Minor935.checkBlock rowCert 0 342=true := by decide +kernel
