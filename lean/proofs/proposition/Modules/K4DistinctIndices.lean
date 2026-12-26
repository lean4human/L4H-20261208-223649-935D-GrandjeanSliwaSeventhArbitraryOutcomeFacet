import SparseCodes
import SmallMinorK4Data

open SliwaSeventhFacet

namespace Minor935K4

def columnInv (full : Array ℕ) (c : ℕ) : ℕ :=
  Minor935Fast.numberLabel full c

def insertIndex (j : ℕ) : List ℕ → List ℕ
  | [] => [j]
  | k :: l => if j=k then k::l else if j≤k then j::k::l else k::insertIndex j l

def orderIndices : List ℕ → List ℕ
  | [] => []
  | j :: l => insertIndex j (orderIndices l)

theorem mem_insertIndex (i j : ℕ) (l : List ℕ) :
    i ∈ insertIndex j l ↔ i=j ∨ i ∈ l := by
  induction l with
  | nil => simp [insertIndex]
  | cons k l ih =>
    by_cases he : j=k
    · subst k; simp [insertIndex]
    · by_cases h : j≤k <;> simp [insertIndex,he,h,ih,or_left_comm]

theorem mem_orderIndices (i : ℕ) (l : List ℕ) : i ∈ orderIndices l ↔ i ∈ l := by
  induction l with
  | nil => rfl
  | cons j l ih => simp [orderIndices,mem_insertIndex,ih]

def chosenIndices (full : Array ℕ) (i : ℕ) : List ℕ :=
  orderIndices (((Minor935Fast.allowedCodes 4 (Minor935Fast.numberLabel rowsData i)).map
    (columnInv full)).filter (fun j => j<342))

def fastSparse (full : Array ℕ) (i : ℕ) : Minor935.Row :=
  Minor935Fast.sparseRow (chosenIndices full i)

theorem chosen_index_mem (full : Array ℕ)
    (hcol : ∀ j : Fin 342, Minor935Fast.numberLabel colsData j.val<343)
    (hInv : ∀ c : Fin 343, columnInv full c.val<342 →
      Minor935Fast.numberLabel colsData (columnInv full c.val)=c.val)
    (hback : ∀ j : Fin 342, columnInv full (Minor935Fast.numberLabel colsData j.val)=j.val)
    (i : ℕ) (j : Fin 342) :
    j.val ∈ chosenIndices full i ↔
      Minor935Fast.bit 4 (Minor935Fast.numberLabel rowsData i)
        (Minor935Fast.numberLabel colsData j.val)=1 := by
  let r := Minor935Fast.numberLabel rowsData i
  rw [Minor935Fast.bit_one_iff_allowed 4 r _ (by decide) (hcol j)]
  unfold chosenIndices
  rw [mem_orderIndices,List.mem_filter]
  simp only [decide_eq_true_eq,j.isLt,and_true,List.mem_map]
  constructor
  · rintro ⟨c,hc,hj⟩
    have hbound : c<343 := by
      unfold Minor935Fast.allowedCodes at hc
      obtain ⟨a,ha,hh⟩ := List.mem_flatMap.mp hc
      obtain ⟨b,hb,hh⟩ := List.mem_flatMap.mp hh
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hh
      have h (v x : ℕ) (hh : v ∈ Minor935Fast.siteChoices 4 r x) : v<7 := by
        rw [Minor935Fast.siteChoices,List.mem_filter] at hh
        have hb := Nat.mod_lt (r/4^x) (by decide : 0<4)
        have hc := Nat.mod_lt (r/4^(x+1)) (by decide : 0<4)
        have hm := hh.1
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
        omega
      have H₁ := h a 0 ha
      have H₂ := h b 2 hb
      have H₃ := h d 4 hd
      norm_num
      omega
    have hh := hInv ⟨c,hbound⟩ (by change columnInv full c<342; rw [hj]; exact j.isLt)
    rw [hj] at hh
    simpa only [hh] using hc
  · intro hc
    exact ⟨_,hc,hback j⟩

theorem sparse_correct (full : Array ℕ)
    (hcol : ∀ j : Fin 342, Minor935Fast.numberLabel colsData j.val<343)
    (hInv : ∀ c : Fin 343, columnInv full c.val<342 →
      Minor935Fast.numberLabel colsData (columnInv full c.val)=c.val)
    (hback : ∀ j : Fin 342, columnInv full (Minor935Fast.numberLabel colsData j.val)=j.val)
    (i : ℕ) (hPair : (chosenIndices full i).Pairwise (· < ·)) :
    fastSparse full i = Minor935.inputRow 4 (by decide) 342 rowsData colsData i := by
  rw [← Minor935Fast.baseRow_eq 4 (by decide)]
  unfold Minor935Fast.baseRow fastSparse
  symm
  refine Minor935Fast.sparseRow_sound 342
    (fun j => Minor935Fast.bit 4 (Minor935Fast.numberLabel rowsData i)
      (Minor935Fast.numberLabel colsData j))
    (chosenIndices full i) ?_ ?_ ?_
  · intro j
    have hh := chosen_index_mem full hcol hInv hback i j
    split
    · exact hh.mp (by assumption)
    · have hex := Minor935Fast.bit_site_zero_one 4 (Minor935Fast.numberLabel rowsData i) 0
        (Minor935Fast.numberLabel colsData j.val%7)
      have hey := Minor935Fast.bit_site_zero_one 4 (Minor935Fast.numberLabel rowsData i) 2
        (Minor935Fast.numberLabel colsData j.val/7%7)
      have hez := Minor935Fast.bit_site_zero_one 4 (Minor935Fast.numberLabel rowsData i) 4
        (Minor935Fast.numberLabel colsData j.val/49%7)
      have hne : Minor935Fast.bit 4 (Minor935Fast.numberLabel rowsData i)
          (Minor935Fast.numberLabel colsData j.val)≠1 := fun he => ‹j.val ∉ chosenIndices full i› (hh.mpr he)
      unfold Minor935Fast.bit at hne ⊢
      norm_num only at hne ⊢
      rcases hex with A|A <;> rcases hey with B|B <;> rcases hez with C|C <;> simp_all
  · exact hPair
  · intro j hj
    unfold chosenIndices at hj
    rw [mem_orderIndices,List.mem_filter] at hj
    exact of_decide_eq_true hj.2

end Minor935K4
