import SparseInput
import Mathlib.Data.Nat.Digits.Defs

open SliwaSeventhFacet

abbrev SliwaSeventhFacet.readDigit (b n i : ℕ) : ℕ := n/b^i%b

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

namespace Minor935Fast

theorem bit_site_zero_one (K r a v : ℕ) : siteCode K r a v=0 ∨ siteCode K r a v=1 := by
  unfold siteCode
  split
  · exact Or.inr rfl
  · split <;> split <;> simp

theorem mem_siteChoices (K r a v : ℕ) (hK : 2≤K) :
    v ∈ siteChoices K r a ↔ siteCode K r a v=1 := by
  rw [siteChoices,List.mem_filter]
  simp only [beq_iff_eq, List.mem_cons,List.not_mem_nil,or_false]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  unfold siteCode at h
  split at h
  · tauto
  · split at h
    · split at h <;> simp_all
    · split at h
      · right; right; omega
      · simp at h

private theorem packed_digits_three (w i j k : ℕ)
    (hw : 0<w) (hi : i<w) (hj : j<w) (hk : k<w) :
    let x := i+w*j+w*w*k
    x%w=i ∧ x/w%w=j ∧ x/w^2%w=k := by
  have hx : i+w*j+w*w*k=Nat.ofDigits w [i,j,k] := by simp [Nat.ofDigits]; ring
  have hgood : ∀ v ∈ [i,j,k], v<w := by simp; omega
  have hd₀ := pack_digits w hw [i,j,k] hgood 0
  have hd₁ := pack_digits w hw [i,j,k] hgood 1
  have hd₂ := pack_digits w hw [i,j,k] hgood 2
  simp only [← hx,readDigit,pow_zero,Nat.div_one,pow_one] at hd₀ hd₁ hd₂
  exact ⟨hd₀,hd₁,hd₂⟩

theorem bit_one_iff_allowed (K r c : ℕ) (hK : 2≤K) (hc : c<(2*K-1)^3) :
    bit K r c=1 ↔ c ∈ allowedCodes K r := by
  let w := 2*K-1
  have hw : 0<w := by dsimp [w]; omega
  let i := c%w
  let j := c/w%w
  let k := c/w^2%w
  have hk : c/w^2<w := (Nat.div_lt_iff_lt_mul (pow_pos hw 2)).mpr (by simpa [pow_succ,w,mul_comm] using hc)
  have hd₁ := Nat.div_add_mod (c/w) w
  have hd₂ := Nat.div_add_mod c w
  rw [Nat.div_div_eq_div_mul,← pow_two] at hd₁
  have hd₃ : w*(w*(c/w^2)+j)+i=c := by rw [hd₁,hd₂]
  have hcode : c=i+w*j+w*w*k := by
    dsimp [k]
    rw [Nat.mod_eq_of_lt hk]
    linear_combination -hd₃
  constructor
  · intro h
    have he₀ := bit_site_zero_one K r 0 i
    have he₁ := bit_site_zero_one K r 2 j
    have he₂ := bit_site_zero_one K r 4 k
    change siteCode K r 0 i * (siteCode K r 2 j * siteCode K r 4 k)=1 at h
    have h' : siteCode K r 0 i=1 ∧ siteCode K r 2 j=1 ∧ siteCode K r 4 k=1 := by
      rcases he₀ with A|A <;> rcases he₁ with B|B <;> rcases he₂ with C|C <;> simp_all
    clear h
    refine List.mem_flatMap.mpr ⟨i,(mem_siteChoices K r 0 i hK).mpr h'.1,?_⟩
    exact List.mem_flatMap.mpr ⟨j,(mem_siteChoices K r 2 j hK).mpr h'.2.1,
      List.mem_map.mpr ⟨k,(mem_siteChoices K r 4 k hK).mpr h'.2.2,hcode.symm⟩⟩
  · intro h
    obtain ⟨i',hi',l⟩ := List.mem_flatMap.mp h
    obtain ⟨j',hj',l⟩ := List.mem_flatMap.mp l
    obtain ⟨k',hk',rfl⟩ := List.mem_map.mp l
    have bound (v a : ℕ) (hv : v ∈ siteChoices K r a) : v<w := by
      rw [siteChoices,List.mem_filter] at hv
      have h₀ := Nat.mod_lt (r/K^a) (show 0<K by omega)
      have h₁ := Nat.mod_lt (r/K^(a+1)) (show 0<K by omega)
      have hh := hv.1
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hh
      dsimp [w]
      omega
    have h := packed_digits_three w i' j' k' hw (bound i' 0 hi') (bound j' 2 hj') (bound k' 4 hk')
    simp only [bit,← show w=2*K-1 from rfl,h.1,h.2.1,h.2.2,
      (mem_siteChoices K r 0 i' hK).mp hi',(mem_siteChoices K r 2 j' hK).mp hj',
      (mem_siteChoices K r 4 k' hK).mp hk',mul_one]

end Minor935Fast
