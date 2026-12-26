import FacetReduction
import Mathlib.Algebra.Field.ZMod

open scoped BigOperators
open SliwaSeventhFacet

abbrev Minor935.Row := List (Nat × Nat)

structure Minor935.Step where
  prior : Minor935.Row
  scale : Nat
  tail : Minor935.Row

def Minor935.eval (p : Nat) (v : Nat → ZMod p) : Minor935.Row → ZMod p
  | [] => 0
  | (j, a) :: rest => (a : ZMod p) * v j + Minor935.eval p v rest

def Minor935.insert (p j a : Nat) : Minor935.Row → Minor935.Row
  | [] => [(j, a)]
  | (k, b) :: rest =>
    if j = k then
      let value := (a + b) % p
      if value = 0 then rest else (k, value) :: rest
    else if j < k then (j, a) :: (k, b) :: rest
    else (k, b) :: Minor935.insert p j a rest

private theorem Minor935.evalInsert (p j a : Nat) (v : Nat → ZMod p) (row : Minor935.Row) :
    Minor935.eval p v (Minor935.insert p j a row) =
      (a : ZMod p) * v j + Minor935.eval p v row := by
  induction row with
  | nil => simp [Minor935.insert, Minor935.eval]
  | cons cell rest ih =>
    obtain ⟨k, b⟩ := cell
    by_cases h : j = k
    · subst k
      by_cases hz : (a + b) % p = 0
      · have hs : (a : ZMod p) + (b : ZMod p) = 0 := by
          have hh := congrArg (fun n : Nat => (n : ZMod p)) hz
          simpa only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_zero] using hh
        simp only [Minor935.insert, ite_true, ite_eq_left hz, Minor935.eval]
        rw [← add_assoc, ← add_mul, hs, zero_mul, zero_add]
      · simp only [Minor935.insert, ite_true, ite_eq_right hz, Minor935.eval,
          ZMod.natCast_mod, Nat.cast_add, add_mul, add_assoc]
    · by_cases hl : j < k
      · simp [Minor935.insert, h, hl, Minor935.eval]
      · simp only [Minor935.insert, ite_eq_right h, ite_eq_right hl, Minor935.eval, ih]
        ring

def Minor935.axpy (p a : Nat) (base : Minor935.Row) : Minor935.Row → Minor935.Row
  | [] => base
  | (j, b) :: rest =>
    let value := (a * b) % p
    let tail := Minor935.axpy p a base rest
    if value = 0 then tail else Minor935.insert p j value tail

private theorem Minor935.evalAxpy (p a : Nat) (v : Nat → ZMod p)
    (base extra : Minor935.Row) :
    Minor935.eval p v (Minor935.axpy p a base extra) =
      Minor935.eval p v base + (a : ZMod p) * Minor935.eval p v extra := by
  induction extra with
  | nil => simp [Minor935.axpy, Minor935.eval]
  | cons cell rest ih =>
    obtain ⟨j, b⟩ := cell
    by_cases hz : (a * b) % p = 0
    · have hs : (a : ZMod p) * (b : ZMod p) = 0 := by
        have hh := congrArg (fun n : Nat => (n : ZMod p)) hz
        simpa only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_zero] using hh
      simp only [Minor935.axpy, ite_eq_left hz, Minor935.eval, ih, mul_add,
        ← mul_assoc (a : ZMod p) (b : ZMod p) (v j), hs, zero_mul, zero_add]
    · simp only [Minor935.axpy, ite_eq_right hz, Minor935.evalInsert, Minor935.eval, ih,
        ZMod.natCast_mod, Nat.cast_mul]
      ring

def Minor935.scaleRow (p a : Nat) (row : Minor935.Row) : Minor935.Row :=
  row.map fun c => (c.1, (a * c.2) % p)

private theorem Minor935.evalScale (p a : Nat) (v : Nat → ZMod p) (row : Minor935.Row) :
    Minor935.eval p v (Minor935.scaleRow p a row) =
      (a : ZMod p) * Minor935.eval p v row := by
  induction row with
  | nil => simp [Minor935.scaleRow, Minor935.eval]
  | cons cell rest ih =>
    obtain ⟨j, b⟩ := cell
    change (((a * b) % p : Nat) : ZMod p) * v j + Minor935.eval p v
      (Minor935.scaleRow p a rest) =
      (a : ZMod p) * ((b : ZMod p) * v j + Minor935.eval p v rest)
    rw [ZMod.natCast_mod, Nat.cast_mul, ih]
    ring

def Minor935.all (check : α → Bool) : List α → Bool
  | [] => true
  | a :: rest => check a && Minor935.all check rest

private theorem Minor935.allOfMem {check : α → Bool} {xs : List α}
    (h : Minor935.all check xs = true) {a : α} (ha : a ∈ xs) : check a = true := by
  induction xs with
  | nil => simp at ha
  | cons b bs ih =>
    have hh : check b = true ∧ Minor935.all check bs = true := by simpa [Minor935.all] using h
    rcases List.mem_cons.mp ha with he | hm
    · subst a
      exact hh.1
    · exact ih hh.2 hm

def Minor935.checkBlock (test : Nat → Bool) (lo count : Nat) : Bool :=
  Minor935.all (fun j => test (lo + j)) (List.range count)

theorem Minor935.checkBlock_sound {test : Nat → Bool} {lo count i : Nat}
    (h : Minor935.checkBlock test lo count = true) (hlo : lo ≤ i) (hhi : i < lo + count) :
    test i = true := by
  have hd : i - lo ∈ List.range count := List.mem_range.mpr (by omega)
  have hh : Minor935.all (fun j => test (lo + j)) (List.range count) = true := h
  have he : test (lo + (i - lo)) = true := Minor935.allOfMem hh hd
  simpa only [Nat.add_sub_of_le hlo] using he

def Minor935.stepAt (steps : Array Minor935.Step) (i : Nat) : Minor935.Step :=
  (steps[i]?).getD ⟨[], 0, []⟩

def Minor935.upper (steps : Array Minor935.Step) (i : Nat) : Minor935.Row :=
  (i, 1) :: (Minor935.stepAt steps i).tail

def Minor935.reduced (p : Nat) (steps : Array Minor935.Step)
    (input : Nat → Minor935.Row) (i : Nat) : Minor935.Row :=
  let step := Minor935.stepAt steps i
  let v := step.prior.foldl
    (fun acc op => Minor935.axpy p op.2 acc (Minor935.upper steps op.1)) (input i)
  Minor935.scaleRow p step.scale v

def Minor935.checkRow (p : Nat) (input : Nat → Minor935.Row)
    (steps : Array Minor935.Step) (i : Nat) : Bool :=
  let step := Minor935.stepAt steps i
  decide (Minor935.all (fun op => decide (op.1 < i)) step.prior = true ∧
    Minor935.all (fun entry => decide (i < entry.1)) step.tail = true ∧
    Minor935.reduced p steps input i = Minor935.upper steps i)

private theorem Minor935.evalFold (p : Nat) (v : Nat → ZMod p)
    (step : Nat → Minor935.Row) (base ops : Minor935.Row)
    (h : ∀ op ∈ ops, Minor935.eval p v (step op.1) = 0) :
    Minor935.eval p v
      (ops.foldl (fun acc op => Minor935.axpy p op.2 acc (step op.1)) base) =
      Minor935.eval p v base := by
  induction ops generalizing base with
  | nil => rfl
  | cons op rest ih =>
    simp only [List.foldl_cons]
    rw [ih _ (fun e he => h e (List.mem_cons_of_mem _ he)), Minor935.evalAxpy,
      h op (by simp), mul_zero, add_zero]

private theorem Minor935.evalZero (p : Nat) (v : Nat → ZMod p) (row : Minor935.Row)
    (h : ∀ cell ∈ row, v cell.1 = 0) : Minor935.eval p v row = 0 := by
  induction row with
  | nil => rfl
  | cons cell rest ih =>
    obtain ⟨j, a⟩ := cell
    simp only [Minor935.eval]
    rw [h (j, a) (by simp), mul_zero, zero_add, ih (fun e he => h e (List.mem_cons_of_mem _ he))]

private theorem Minor935.checkedKernel (p n : Nat) (input : Nat → Minor935.Row)
    (steps : Array Minor935.Step)
    (hcheck : ∀ i, i < n → Minor935.checkRow p input steps i = true)
    (v : Nat → ZMod p) (hout : ∀ i, n ≤ i → v i = 0)
    (hinput : ∀ i, i < n → Minor935.eval p v (input i) = 0) :
    ∀ i, i < n → v i = 0 := by
  have hc (i : Nat) (hi : i < n) :
      Minor935.all (fun op => decide (op.1 < i)) (Minor935.stepAt steps i).prior = true ∧
      Minor935.all (fun e => decide (i < e.1)) (Minor935.stepAt steps i).tail = true ∧
      Minor935.reduced p steps input i = Minor935.upper steps i :=
    of_decide_eq_true (hcheck i hi)
  have hupper (i : Nat) : i < n → Minor935.eval p v (Minor935.upper steps i) = 0 := by
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      obtain ⟨hp, _, he⟩ := hc i hi
      have hprior (op : Nat × Nat) (hm : op ∈ (Minor935.stepAt steps i).prior) :
          Minor935.eval p v (Minor935.upper steps op.1) = 0 := by
        have hlt : op.1 < i := of_decide_eq_true (Minor935.allOfMem hp hm)
        exact ih op.1 hlt (lt_trans hlt hi)
      rw [← he, Minor935.reduced, Minor935.evalScale, Minor935.evalFold _ _ _ _ _ hprior,
        hinput i hi, mul_zero]
  have backward (m : Nat) : ∀ i, i < n → n - i = m → v i = 0 := by
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro i hi hm
      have ht := (hc i hi).2.1
      have hz : Minor935.eval p v (Minor935.stepAt steps i).tail = 0 := by
        apply Minor935.evalZero
        intro cell hcell
        have hlt : i < cell.1 := of_decide_eq_true (Minor935.allOfMem ht hcell)
        by_cases he : cell.1 < n
        · exact ih (n - cell.1) (by omega) cell.1 he rfl
        · exact hout cell.1 (by omega)
      simpa only [Minor935.upper, Minor935.eval, Nat.cast_one, one_mul, hz, add_zero]
        using hupper i hi
  intro i hi
  exact backward (n - i) i hi rfl

def Minor935.decodeStrategy (K : Nat) (hK : 0 < K) (code : Nat) : Strategy K :=
  let digit (j : Nat) : Fin K := ⟨(code / K^j) % K, Nat.mod_lt _ hK⟩
  (fun j => digit j.val, fun j => digit (2 + j.val), fun j => digit (4 + j.val))

def Minor935.decodeSite (K code : Nat) : SiteIndex K :=
  if hz : code = 0 then none else
  if hk : code < K then some (0, ⟨⟨code, hk⟩, hz⟩) else
  if hd : code - K + 1 < K then some (1, ⟨⟨code - K + 1, hd⟩, by simp⟩)
  else none

def Minor935.decodeColumn (K code : Nat) : ProductIndex K :=
  let w := 2 * K - 1
  (Minor935.decodeSite K (code % w), Minor935.decodeSite K ((code / w) % w),
    Minor935.decodeSite K ((code / w^2) % w))

def Minor935.siteBit {K : Nat} : SiteIndex K → Site K → Nat
  | none, _ => 1
  | some (j, a), v => if v j = a.val then 1 else 0

def Minor935.columnBit {K : Nat} (c : ProductIndex K) (a : Strategy K) : Nat :=
  Minor935.siteBit c.1 a.1 *
    (Minor935.siteBit c.2.1 a.2.1 * Minor935.siteBit c.2.2 a.2.2)

private theorem Minor935.castSiteBit {K : Nat} (c : SiteIndex K) (a : Site K) :
    (Minor935.siteBit c a : ℝ) = siteColumn c a := by
  rcases c with _ | ⟨j, b⟩
  · simp [Minor935.siteBit, siteColumn]
  · by_cases h : a j = b.val <;> simp [Minor935.siteBit, siteColumn, siteIndicator, h]

private theorem Minor935.castColumnBit {K : Nat} (c : ProductIndex K) (a : Strategy K) :
    (Minor935.columnBit c a : ℝ) = productColumn c a := by
  simp only [Minor935.columnBit, productColumn, Nat.cast_mul, Minor935.castSiteBit]

def Minor935.label (data : Array Nat) (i : Nat) : Nat := (data[i]?).getD 0

def Minor935.bit (K : Nat) (hK : 0 < K) (rowData colData : Array Nat) (i j : Nat) : Nat :=
  Minor935.columnBit (Minor935.decodeColumn K (Minor935.label colData j))
    (Minor935.decodeStrategy K hK (Minor935.label rowData i))

def Minor935.saturatorDecidable {K : Nat} (a : Strategy K) :
    Decidable (saturationStratum (K : ℤ) (baseSum a) (otherSum a) (partySums a)) := by
  unfold saturationStratum inBox onAxis
  infer_instance

def Minor935.checkSaturator (K : Nat) (hK : 0 < K) (data : Array Nat) (i : Nat) : Bool :=
  let a := Minor935.decodeStrategy K hK (Minor935.label data i)
  @decide _ (Minor935.saturatorDecidable a)

def Minor935.dropZeros : Minor935.Row → Minor935.Row
  | [] => []
  | (j, c) :: rest =>
    if c = 0 then Minor935.dropZeros rest else (j, c) :: Minor935.dropZeros rest

private theorem Minor935.evalDrop (p : Nat) (v : Nat → ZMod p) (row : Minor935.Row) :
    Minor935.eval p v (Minor935.dropZeros row) = Minor935.eval p v row := by
  induction row with
  | nil => rfl
  | cons cell rest ih =>
    obtain ⟨j, c⟩ := cell
    by_cases h : c = 0 <;> simp [Minor935.dropZeros, Minor935.eval, h, ih]

private theorem Minor935.evalSum (p : Nat) (v : Nat → ZMod p) (row : Minor935.Row) :
    Minor935.eval p v row = (row.map fun c => (c.2 : ZMod p) * v c.1).sum := by
  induction row with
  | nil => rfl
  | cons cell rest ih =>
    obtain ⟨j, c⟩ := cell
    simp [Minor935.eval, ih]

def Minor935.inputRow (K : Nat) (hK : 0 < K) (n : Nat)
    (rowData colData : Array Nat) (i : Nat) : Minor935.Row :=
  Minor935.dropZeros (List.ofFn fun j : Fin n => (j.val, Minor935.bit K hK rowData colData i j.val))

def Minor935.integerMatrix (K : Nat) (hK : 0 < K) (n : Nat)
    (rowData colData : Array Nat) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => (Minor935.bit K hK rowData colData i.val j.val : ℤ)

private def Minor935.extend {p n : Nat} (v : Fin n → ZMod p) (i : Nat) : ZMod p :=
  if hi : i < n then v ⟨i, hi⟩ else 0

private theorem Minor935.inputEval {p K n : Nat} (hK : 0 < K) (rowData colData : Array Nat)
    (v : Fin n → ZMod p) (i : Fin n) :
    Minor935.eval p (Minor935.extend v) (Minor935.inputRow K hK n rowData colData i.val) =
      ((Minor935.integerMatrix K hK n rowData colData).map (Int.castRingHom (ZMod p))).mulVec v i := by
  rw [Minor935.inputRow, Minor935.evalDrop, Minor935.evalSum, List.map_ofFn, List.sum_ofFn]
  change (∑ j : Fin n, (Minor935.bit K hK rowData colData i.val j.val : ZMod p) *
    Minor935.extend v j.val) =
      ∑ j : Fin n, ((Minor935.bit K hK rowData colData i.val j.val : ℤ) : ZMod p) * v j
  apply Finset.sum_congr rfl
  intro j _
  simp [Minor935.extend, j.isLt]

theorem Minor935.detOfChecks {K n p : Nat} [Fact (Nat.Prime p)]
    (hK : 0 < K) (rowData colData : Array Nat) (steps : Array Minor935.Step)
    (hcheck : ∀ i, i < n → Minor935.checkRow p (Minor935.inputRow K hK n rowData colData) steps i = true) :
    ((Minor935.integerMatrix K hK n rowData colData).map (Int.castRingHom (ZMod p))).det ≠ 0 := by
  let M := (Minor935.integerMatrix K hK n rowData colData).map (Int.castRingHom (ZMod p))
  have hker (v : Fin n → ZMod p) (hv : M.mulVec v = 0) : v = 0 := by
    have hout (i : Nat) (hi : n ≤ i) : Minor935.extend v i = 0 := by
      simp [Minor935.extend, Nat.not_lt.mpr hi]
    have hz := Minor935.checkedKernel p n (Minor935.inputRow K hK n rowData colData)
      steps hcheck (Minor935.extend v) hout
      (fun i hi => (Minor935.inputEval hK rowData colData v ⟨i, hi⟩).trans (congrFun hv ⟨i, hi⟩))
    funext i
    simpa [Minor935.extend, i.isLt] using hz i.val i.isLt
  have hinj : Function.Injective M.mulVec := by
    intro v w he
    apply sub_eq_zero.mp
    apply hker
    change M.mulVecLin (v - w) = 0
    rw [map_sub]
    change M.mulVec v - M.mulVec w = 0
    rw [he, sub_self]
  exact ((Matrix.isUnit_iff_isUnit_det M).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)).ne_zero

theorem Minor935.rankLower {K n p : Nat} [Fact (Nat.Prime p)]
    (hK : 0 < K) (rowData colData : Array Nat) (steps : Array Minor935.Step)
    (hrow : ∀ i, i < n → Minor935.checkSaturator K hK rowData i = true)
    (hcheck : ∀ i, i < n → Minor935.checkRow p (Minor935.inputRow K hK n rowData colData) steps i = true) :
    n ≤ Module.finrank ℝ
      (LinearMap.range (deterministicEval (Subtype.val : Saturator K → Strategy K))) := by
  let rows (i : Fin n) : Saturator K := by
    let a := Minor935.decodeStrategy K hK (Minor935.label rowData i.val)
    exact ⟨a, @of_decide_eq_true _ (Minor935.saturatorDecidable a) (hrow i.val i.isLt)⟩
  let cols (j : Fin n) : ProductIndex K := Minor935.decodeColumn K (Minor935.label colData j.val)
  apply minor_rank_lower (p := p) rows cols (Minor935.integerMatrix K hK n rowData colData)
  · intro i j
    simpa only [Minor935.integerMatrix, Minor935.bit, Int.cast_natCast, rows, cols]
      using Minor935.castColumnBit (cols j) (rows i).val
  · exact Minor935.detOfChecks hK rowData colData steps hcheck
