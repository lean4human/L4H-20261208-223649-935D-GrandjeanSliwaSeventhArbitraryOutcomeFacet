import FastMinor

open scoped BigOperators
open SliwaSeventhFacet

namespace Minor935Fast

def baseRow (K n : ℕ) (r : ℕ) (cols : Array ℕ) : Minor935.Row :=
  Minor935.dropZeros (List.ofFn fun j : Fin n => (j.val,bit K r (numberLabel cols j.val)))

theorem baseRow_eq (K : ℕ) (hK : 2≤K) (n : ℕ) (r c : Array ℕ) (i : ℕ) :
    baseRow K n (numberLabel r i) c = Minor935.inputRow K (by omega) n r c i := by
  unfold baseRow Minor935.inputRow Minor935.bit
  congr 1
  apply congrArg List.ofFn
  funext j
  exact Prod.ext rfl (bit_eq K hK _ _).symm

def sparseRow (ix : List ℕ) : Minor935.Row := ix.map fun i => (i,1)

theorem sparseRow_sound (n : ℕ) (plate : ℕ → ℕ) (ix : List ℕ)
    (hcode : ∀ j : Fin n, plate j.val = if j.val ∈ ix then 1 else 0)
    (hix : ix.Pairwise (· < ·)) (hrange : ∀ j ∈ ix, j<n) :
    Minor935.dropZeros (List.ofFn fun j : Fin n => (j.val,plate j.val)) = sparseRow ix := by
  have base (m r : ℕ) (hs : m+r=n) (ix' : List ℕ)
      (hcode' : ∀ j : Fin r, plate (m+j.val) = if m+j.val ∈ ix' then 1 else 0)
      (hx' : ix'.Pairwise (· < ·)) (hr : ∀ j ∈ ix', m≤j ∧ j<n) :
      Minor935.dropZeros (List.ofFn fun j : Fin r => (m+j.val,plate (m+j.val))) =
        sparseRow ix' := by
    induction r generalizing m ix' with
    | zero =>
      cases ix' with
      | nil => rfl
      | cons j l =>
        have h := hr j (by simp)
        omega
    | succ r ih =>
      rw [List.ofFn_succ]
      simp only [Fin.val_zero,add_zero,Fin.val_succ,Minor935.dropZeros]
      by_cases hm : m ∈ ix'
      · cases ix' with
        | nil => simp at hm
        | cons j l =>
          have hj := hr j (by simp)
          have hpair := List.pairwise_cons.mp hx'
          have he : j=m := by
            rcases List.mem_cons.mp hm with hh | hh
            · exact hh.symm
            · have := hpair.1 m hh
              omega
          subst j
          have hz := hcode' 0
          simp only [Fin.val_zero,add_zero,List.mem_cons_self,ite_true] at hz
          rw [hz]
          simp only [one_ne_zero,ite_false,sparseRow,List.map_cons]
          congr 1
          have hi := ih (m+1) (by omega) l
            (fun j => by
              have h := hcode' j.succ
              simp only [Fin.val_succ,List.mem_cons] at h
              have hne : m+(j.val+1)≠m := by omega
              simpa only [hne,false_or,Nat.add_assoc, Nat.add_comm (1:ℕ) j.val] using h)
            hpair.2 (fun j hj => ⟨by have := hpair.1 j hj; omega,(hr j (List.mem_cons_of_mem _ hj)).2⟩)
          simpa only [sparseRow,Nat.add_assoc, Nat.add_comm (1:ℕ)] using hi
      · have hz := hcode' 0
        simp only [Fin.val_zero,add_zero,ite_eq_right hm] at hz
        rw [hz]
        simp only [ite_true]
        have hi := ih (m+1) (by omega) ix'
          (fun j => by simpa only [Fin.val_succ,Nat.add_assoc, Nat.add_comm (1:ℕ) j.val] using hcode' j.succ)
          hx' (fun j hj => by
            have h := hr j hj
            have hn : j≠m := by rintro rfl; exact hm hj
            omega)
        simpa only [Nat.add_assoc, Nat.add_comm (1:ℕ)] using hi
  simpa only [zero_add] using base 0 n (by omega) ix
    (fun j => by simpa only [zero_add] using hcode j) hix (fun j hj => ⟨Nat.zero_le _,hrange j hj⟩)

end Minor935Fast
