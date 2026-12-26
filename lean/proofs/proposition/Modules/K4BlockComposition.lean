import Minor935Arithmetic

namespace Minor935K4

private theorem all_of_pointwise {α : Type} (test : α → Bool) (xs : List α)
    (h : ∀ x ∈ xs, test x = true) : Minor935.all test xs = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (List.mem_cons_self)
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp [Minor935.all, hx, hxs]

theorem checkBlock_of_range (test : ℕ → Bool) (lo len : ℕ)
    (h : ∀ i, lo ≤ i → i < lo+len → test i = true) :
    Minor935.checkBlock test lo len = true := by
  unfold Minor935.checkBlock
  apply all_of_pointwise
  intro j hj
  have hlt := List.mem_range.mp hj
  exact h (lo+j) (by omega) (by omega)

theorem join_checkBlock {test : ℕ → Bool} {lo n m : ℕ}
    (h₁ : Minor935.checkBlock test lo n = true)
    (h₂ : Minor935.checkBlock test (lo+n) m = true) :
    Minor935.checkBlock test lo (n+m) = true := by
  apply checkBlock_of_range
  intro i hlo hhi
  by_cases hi : i<lo+n
  · exact Minor935.checkBlock_sound h₁ hlo hi
  · exact Minor935.checkBlock_sound h₂ (by omega) (by omega)

end Minor935K4
