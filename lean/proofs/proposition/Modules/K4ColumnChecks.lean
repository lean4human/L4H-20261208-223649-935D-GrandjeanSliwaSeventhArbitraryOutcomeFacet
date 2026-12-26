import K4BlockComposition
import K4ColumnsInverse0
import K4ColumnsInverse128
import K4ColumnsInverse256
import K4ColumnsBack0
import K4ColumnsBack128
import K4ColumnsBack256
import K4ColumnsSaturators0
import K4ColumnsSaturators128
import K4ColumnsSaturators256

namespace Minor935K4

theorem inverse_all : Minor935.checkBlock checkInv 0 343=true :=
  @join_checkBlock checkInv 0 256 87 (@join_checkBlock checkInv 0 128 128 inverse_0 inverse_128) inverse_256

theorem back_all : Minor935.checkBlock checkBack 0 342=true :=
  @join_checkBlock checkBack 0 256 86 (@join_checkBlock checkBack 0 128 128 back_0 back_128) back_256

theorem saturation_all : Minor935.checkBlock fastSaturator 0 342=true :=
  @join_checkBlock fastSaturator 0 256 86 (@join_checkBlock fastSaturator 0 128 128 saturation_0 saturation_128) saturation_256

end Minor935K4
