import Mathlib.Data.Nat.Basic

abbrev Minor935.Row := List (Nat × Nat)

structure Minor935.Step where
  prior : Minor935.Row
  scale : Nat
  tail : Minor935.Row

def Minor935.insert (p j a : Nat) : Minor935.Row → Minor935.Row
  | [] => [(j, a)]
  | (k, b) :: rest =>
    if j = k then
      let value := (a + b) % p
      if value = 0 then rest else (k, value) :: rest
    else if j < k then (j, a) :: (k, b) :: rest
    else (k, b) :: Minor935.insert p j a rest

def Minor935.axpy (p a : Nat) (base : Minor935.Row) : Minor935.Row → Minor935.Row
  | [] => base
  | (j, b) :: rest =>
    let value := (a * b) % p
    let tail := Minor935.axpy p a base rest
    if value = 0 then tail else Minor935.insert p j value tail

def Minor935.scaleRow (p a : Nat) (row : Minor935.Row) : Minor935.Row :=
  row.map fun c => (c.1, (a * c.2) % p)

def Minor935.all (check : α → Bool) : List α → Bool
  | [] => true
  | a :: rest => check a && Minor935.all check rest

theorem Minor935.allOfMem {check : α → Bool} {xs : List α}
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
