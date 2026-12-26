import SmallMinorK4Data
import Minor935Codes

namespace Minor935K4

def columnInv (full : Array ℕ) (c : ℕ) : ℕ :=
  Minor935Fast.numberLabel full c

def insertIndex (j : ℕ) : List ℕ → List ℕ
  | [] => [j]
  | k :: l => if j=k then k::l else if j≤k then j::k::l else k::insertIndex j l

def orderIndices : List ℕ → List ℕ
  | [] => []
  | j :: l => insertIndex j (orderIndices l)

def chosenIndices (full : Array ℕ) (i : ℕ) : List ℕ :=
  orderIndices (((Minor935Fast.allowedCodes 4 (Minor935Fast.numberLabel rowsData i)).map
    (columnInv full)).filter (fun j => j<342))

def fastSparse (full : Array ℕ) (i : ℕ) : Minor935.Row :=
  Minor935Fast.sparseRow (chosenIndices full i)

end Minor935K4
