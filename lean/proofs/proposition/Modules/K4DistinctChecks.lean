import K4DistinctIndices
import K4CheckData

open SliwaSeventhFacet

namespace Minor935K4
def cert (i : Nat) : Bool :=
  Minor935.checkRow 13 (Minor935.inputRow 4 (by decide) 342 rowsData colsData) witnessData i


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
      have hz : Minor935Fast.numberLabel rowsData 341=0 := by decide +kernel
      have he := sparse_correct fullInv hcol hInv hback 341 (by
        apply pairwise_of_test
        exact (boolAnd (hS 341 (by decide))).1)
      have hleft : fastSparse fullInv j=fastSparse fullInv 341 := by
        simp only [fastSparse,chosenIndices,hr,hz]
      have hright : Minor935.inputRow 4 (by decide) 342 rowsData colsData j =
          Minor935.inputRow 4 (by decide) 342 rowsData colsData 341 := by
        rw [← Minor935Fast.baseRow_eq 4 (by decide), ← Minor935Fast.baseRow_eq 4 (by decide),hr,hz]
      exact hleft.trans (he.trans hright.symm)
  intro i hi
  have hh := (boolAnd (hS i hi)).2
  unfold cert
  rw [show fastSparse fullInv = Minor935.inputRow 4 (by decide) 342 rowsData colsData by
    funext j; exact allRows j] at hh
  exact hh


private theorem rowCodeSaturates_sound (code : ℕ) (hi : rowCodeSaturates code = true) :
    let a := Minor935.decodeStrategy 4 (by decide) code
    saturationStratum 4 (baseSum a) (otherSum a) (partySums a) := by
  unfold rowCodeSaturates at hi
  have h := of_decide_eq_true hi
  unfold Minor935.decodeStrategy baseSum otherSum partySums
  simp only [Fin.val_zero, Fin.val_one]
  unfold saturationStratum inBox onAxis tripleTotal
  norm_num only [Prod.mk.injEq, Nat.reduceAdd, Nat.reducePow, Nat.div_one, Nat.cast_ofNat]
  simp only [and_assoc, or_assoc]
  exact_mod_cast h

theorem fastSaturator_sound (i : ℕ) (hi : fastSaturator i = true) :
    Minor935.checkSaturator 4 (by decide) rowsData i = true := by
  unfold Minor935.checkSaturator
  exact @decide_eq_true _ (Minor935.saturatorDecidable _)
    (rowCodeSaturates_sound (Minor935.label rowsData i) hi)

end Minor935K4
