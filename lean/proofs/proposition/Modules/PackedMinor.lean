import CodedMinor
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.LinearAlgebra.Matrix.Block

open scoped BigOperators
open SliwaSeventhFacet

abbrev SliwaSeventhFacet.packedMatrix {n : ℕ} (base p : ℕ) (rows : Fin n → ℕ) :
    Matrix (Fin n) (Fin n) (ZMod p) :=
  fun i j => (readDigit base (rows i) j.val : ZMod p)

theorem SliwaSeventhFacet.pack_digits (b : ℕ) (hb : 0<b) (l : List ℕ)
    (hl : ∀ x ∈ l, x<b) (j : ℕ) :
    readDigit b (Nat.ofDigits b l) j=l.getD j 0 := by
  induction l generalizing j with
  | nil => simp [readDigit,Nat.ofDigits,List.getD]
  | cons x l ih =>
    have hx := hl x (by simp)
    have htail (y : ℕ) (hy : y ∈ l) := hl y (List.mem_cons_of_mem _ hy)
    cases j with
    | zero =>
      simp [readDigit,Nat.ofDigits,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx]
    | succ j =>
      have h := ih htail j
      have hd : Nat.ofDigits b (x::l)/b=Nat.ofDigits b l := by
        simp [Nat.ofDigits,Nat.add_mul_div_left _ _ hb,Nat.div_eq_of_lt hx]
      change Nat.ofDigits b (x::l)/b^(j+1)%b=l.getD j 0
      rw [pow_succ,mul_comm (b^j),← Nat.div_div_eq_div_mul,hd]
      exact h

theorem SliwaSeventhFacet.packedRow_update_det {n : ℕ} (base p : ℕ)
    (R : Fin n → ℕ) (i j : Fin n) (hij : j≠i) (c w : ℕ)
    (h : ∀ k : Fin n,
      (readDigit base w k.val)%p =
        (readDigit base (R i) k.val+c*readDigit base (R j) k.val)%p) :
    (packedMatrix base p (Function.update R i w)).det=(packedMatrix base p R).det := by
  have he :
      packedMatrix base p (Function.update R i w) =
      (packedMatrix base p R).updateRow i
        (packedMatrix base p R i + (c:ZMod p) • packedMatrix base p R j) := by
    ext u v
    by_cases hu : u=i
    · subst u
      simp only [packedMatrix,Function.update_self,Matrix.updateRow_self,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      rw [← Nat.cast_mul,← Nat.cast_add]
      exact (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (h v)
    · simp [packedMatrix,Function.update_of_ne hu,Matrix.updateRow_ne hu]
  rw [he]
  exact Matrix.det_updateRow_add_smul_self (packedMatrix base p R) hij.symm (c:ZMod p)

theorem SliwaSeventhFacet.packed_det_from_triangular {n : ℕ} (base p : ℕ)
    (R : Fin n → ℕ)
    (hlo : ∀ i j : Fin n, j < i → (readDigit base (R i) j.val)%p=0)
    (hdi : (∏ i : Fin n, (readDigit base (R i) i.val : ZMod p))≠0) :
    (packedMatrix base p R).det≠0 := by
  rw [Matrix.det_of_isUpperTriangular (M := packedMatrix base p R) (fun i j h =>
    (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero (hlo i j h)))]
  exact hdi
