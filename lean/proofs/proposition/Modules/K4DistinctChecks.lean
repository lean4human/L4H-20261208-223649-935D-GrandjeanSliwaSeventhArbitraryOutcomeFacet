import K4DistinctIndices

open SliwaSeventhFacet

namespace Minor935K4

def fullInv : Array ℕ := List.toArray [0, 9, 7, 5, 1, 2, 3, 4, 12, 22, 31, 32, 34, 35, 6, 14, 21, 37, 25, 24, 27, 8, 11, 29, 39, 17, 18, 16, 10, 19, 15, 13, 52, 54, 56, 20, 28, 26, 23, 60, 47, 58, 30, 38, 36, 33, 41, 44, 49, 40, 51, 59, 43, 45, 48, 50, 42, 53, 61, 46, 66, 166, 257, 63, 55, 65, 67, 160, 163, 254, 57, 62, 64, 68, 252, 261, 173, 70, 87, 165, 253, 80, 82, 327, 77, 156, 172, 259, 91, 332, 94, 71, 263, 249, 176, 336, 73, 318, 69, 81, 75, 72, 84, 88, 96, 76, 85, 269, 83, 97, 79, 185, 74, 288, 78, 95, 182, 90, 92, 86, 89, 272, 282, 93, 180, 189, 106, 99, 181, 109, 113, 273, 274, 121, 102, 114, 188, 266, 277, 278, 100, 177, 103, 191, 286, 283, 265, 98, 104, 108, 101, 116, 110, 120, 111, 198, 204, 115, 123, 124, 122, 105, 199, 209, 218, 117, 118, 125, 107, 202, 213, 219, 119, 112, 126, 195, 128, 133, 130, 205, 201, 203, 194, 144, 132, 138, 208, 212, 210, 193, 151, 150, 129, 216, 217, 214, 127, 135, 140, 146, 131, 134, 139, 142, 141, 148, 154, 153, 159, 192, 136, 145, 149, 155, 157, 174, 187, 143, 137, 147, 152, 184, 178, 169, 161, 164, 167, 183, 158, 206, 171, 168, 190, 175, 186, 211, 200, 170, 162, 196, 179, 197, 207, 215, 221, 220, 222, 223, 232, 224, 239, 233, 225, 226, 235, 279, 228, 264, 236, 227, 230, 229, 275, 231, 243, 260, 237, 284, 270, 238, 250, 244, 256, 234, 240, 241, 255, 276, 271, 242, 245, 258, 246, 247, 281, 268, 280, 248, 251, 262, 267, 285, 287, 290, 289, 293, 291, 294, 311, 304, 297, 292, 333, 295, 325, 313, 306, 299, 296, 322, 337, 328, 315, 308, 301, 298, 330, 341, 323, 317, 310, 303, 321, 302, 300, 305, 324, 326, 329, 320, 309, 307, 312, 331, 334, 335, 319, 316, 314, 338, 339, 340, 342]

def checkInv (c : ℕ) : Bool :=
  let j := columnInv fullInv c
  j >= 342 || Minor935Fast.numberLabel colsData j == c

def checkBack (j : ℕ) : Bool :=
  let c := Minor935Fast.numberLabel colsData j
  c < 343 && columnInv fullInv c == j

def strictlyAscending : List ℕ → Bool
  | [] => true
  | j :: l => l.all (fun k => decide (j<k)) && strictlyAscending l

private theorem pairwise_of_test (l : List ℕ) :
    strictlyAscending l = true → l.Pairwise (· < ·) := by
  induction l with
  | nil => simp
  | cons j l ih =>
    intro h
    have hh : l.all (fun k => decide (j<k))=true ∧ strictlyAscending l=true := by
      simpa [strictlyAscending] using h
    exact List.pairwise_cons.mpr ⟨fun k hk => of_decide_eq_true ((List.all_eq_true.mp hh.1) k hk),ih hh.2⟩

private theorem boolAnd {a b : Bool} (h : (a && b)=true) : a=true ∧ b=true := by
  cases a <;> cases b <;> simp_all

def sparseCert (i : ℕ) : Bool :=
  strictlyAscending (chosenIndices fullInv i) &&
  Minor935.checkRow 13 (fastSparse fullInv) witnessData i

theorem sparseCert_blocks (hF : ∀ c : ℕ, c<343 → checkInv c=true)
    (hB : ∀ j : ℕ, j<342 → checkBack j=true)
    (hS : ∀ i : ℕ, i<342 → sparseCert i=true) :
    ∀ i : ℕ, i<342 → cert i=true := by
  have hcol (j : Fin 342) : Minor935Fast.numberLabel colsData j.val<343 := by
    have hh := hB j.val j.isLt
    unfold checkBack at hh
    exact of_decide_eq_true (boolAnd hh).1
  have hback (j : Fin 342) : columnInv fullInv (Minor935Fast.numberLabel colsData j.val)=j.val := by
    have hh := hB j.val j.isLt
    unfold checkBack at hh
    exact beq_iff_eq.mp (boolAnd hh).2
  have hInv (c : Fin 343) (hc : columnInv fullInv c.val<342) :
      Minor935Fast.numberLabel colsData (columnInv fullInv c.val)=c.val := by
    have h := hF c.val c.isLt
    unfold checkInv at h
    have he : decide (342≤columnInv fullInv c.val)=false := decide_eq_false (by omega)
    simpa only [he,Bool.false_or,beq_iff_eq] using h
  have allRows (j : ℕ) : fastSparse fullInv j = Minor935.inputRow 4 (by decide) 342 rowsData colsData j := by
    by_cases hlt : j<342
    · have hs := (boolAnd (hS j hlt)).1
      exact sparse_correct fullInv hcol hInv hback j (pairwise_of_test _ hs)
    · have hr : Minor935Fast.numberLabel rowsData j=0 := by
        unfold Minor935Fast.numberLabel
        have hsize : rowsData.size=342 := by decide +kernel
        rw [Array.getElem?_eq_none (by omega)]
        rfl
      have hr₀ : Minor935Fast.numberLabel rowsData 0=0 := by decide +kernel
      have he := sparse_correct fullInv hcol hInv hback 0 (by
        apply pairwise_of_test
        exact (boolAnd (hS 0 (by decide))).1)
      have hleft : fastSparse fullInv j=fastSparse fullInv 0 := by
        simp only [fastSparse,chosenIndices,hr,hr₀]
      have hright : Minor935.inputRow 4 (by decide) 342 rowsData colsData j =
          Minor935.inputRow 4 (by decide) 342 rowsData colsData 0 := by
        rw [← Minor935Fast.baseRow_eq 4 (by decide), ← Minor935Fast.baseRow_eq 4 (by decide),hr,hr₀]
      exact hleft.trans (he.trans hright.symm)
  intro i hi
  have hh := (boolAnd (hS i hi)).2
  unfold cert
  rw [show fastSparse fullInv = Minor935.inputRow 4 (by decide) 342 rowsData colsData by
    funext j; exact allRows j] at hh
  exact hh


end Minor935K4
