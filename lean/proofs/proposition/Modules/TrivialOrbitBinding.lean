import TrivialScalarKernel

open SliwaSeventhFacet

def SliwaSeventhFacet.mixedResidues {K : ℕ} (s : ℤ) (d : ℤ × ℤ × ℤ) : ℕ × ℕ × ℕ :=
  (((s-d.1)%(K:ℤ)).toNat,((s-d.2.1)%(K:ℤ)).toNat,((s-d.2.2)%(K:ℤ)).toNat)

def SliwaSeventhFacet.signedOrbitValue {F : Type*} [Add F] {K : ℕ}
    (f g H₁ H₂ H₃ L₁ L₂ L₃ : ℕ → F) (a : Strategy K) : F :=
  trivialValue f g H₁ H₂ H₃ L₁ L₂ L₃ (baseSum a).toNat (otherSum a).toNat
    (mixedResidues (K := K) (baseSum a) (partySums a))
    (mixedResidues (K := K) (otherSum a) (partySums a))

private theorem mixedResidues_of_box {K : ℕ} (s : ℤ) (d : ℤ × ℤ × ℤ)
    (h₁ : 0 ≤ s-d.1 ∧ s-d.1 < K) (h₂ : 0 ≤ s-d.2.1 ∧ s-d.2.1 < K)
    (h₃ : 0 ≤ s-d.2.2 ∧ s-d.2.2 < K) :
    mixedResidues (K := K) s d = ((s-d.1).toNat,(s-d.2.1).toNat,(s-d.2.2).toNat) := by
  simp [mixedResidues,Int.emod_eq_of_lt h₁.1 h₁.2,Int.emod_eq_of_lt h₂.1 h₂.2,
    Int.emod_eq_of_lt h₃.1 h₃.2]

private theorem neg_residue {K : ℕ} (l : ℤ) (hl : 0 < l ∧ l < K) :
    (-l) % (K:ℤ) = (K:ℤ)-l := by
  rw [residue_neg _ _ (by omega) ⟨hl.1.le,hl.2⟩]
  simp [hl.1.ne']
  ring

private theorem mixed_same {K : ℕ} (s : ℤ) (x y z : ℕ)
    (hx : x<K) (hy : y<K) (hz : z<K) :
    mixedResidues (K := K) s (s-x,s-y,s-z) = (x,y,z) := by
  have hh (w : ℕ) : s-(s-w) = (w:ℤ) := by ring
  simp only [mixedResidues,hh,← Int.natCast_mod]
  simp [Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy,Nat.mod_eq_of_lt hz]

private theorem mixed_succ {K : ℕ} (s : ℤ) (x y z : ℕ)
    (hx : x+1<K) (hy : y+1<K) (hz : z+1<K) :
    mixedResidues (K := K) (s+1) (s-x,s-y,s-z) = (x+1,y+1,z+1) := by
  have hh (w : ℕ) : s+1-(s-w) = (w+1:ℕ) := by push_cast; ring
  simp only [mixedResidues,hh, ← Int.natCast_mod]
  simp [Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy,Nat.mod_eq_of_lt hz]

theorem SliwaSeventhFacet.trivialOrbitKernel {F : Type*} [Field F] [CharZero F]
    {K : ℕ} [NeZero K] (hK : 5 ≤ K) (f g H₁ H₂ H₃ L₁ L₂ L₃ : ℕ → F)
    (hzero : ∀ a : Saturator K, signedOrbitValue f g H₁ H₂ H₃ L₁ L₂ L₃ a.val = 0) :
    ∃ c : F, ∀ a : Strategy K,
      signedOrbitValue f g H₁ H₂ H₃ L₁ L₂ L₃ a =
        c * trivialSlack K (baseSum a).toNat (otherSum a).toNat
          (mixedResidues (K := K) (baseSum a) (partySums a))
          (mixedResidues (K := K) (otherSum a) (partySums a)) := by
  have hd (x y z : ℕ) (h : x+y+z<K) :
      trivialValue f g H₁ H₂ H₃ L₁ L₂ L₃ (x+y+z) (x+y+z) (x,y,z) (x,y,z)=0 := by
    let s := ((x+y+z : ℕ) : ℤ)
    obtain ⟨a,ha,hb,hc⟩ := diagonal_stratum_realized (K := K) s ⟨by omega,by omega⟩
      ((x:ℤ),(y:ℤ),(z:ℤ)) ⟨by positivity,by change 0 ≤ (y:ℤ); positivity,by change 0 ≤ (z:ℤ); positivity⟩
      (by simp [s,tripleTotal])
    have h := hzero a
    unfold signedOrbitValue at h
    rw [ha,hb,hc,mixed_same s x y z (by omega) (by omega) (by omega)] at h
    simpa only [s,Int.toNat_natCast] using h
  have hadj (x y z : ℕ) (h : x+y+z≤K-3) :
      trivialValue f g H₁ H₂ H₃ L₁ L₂ L₃ (x+y+z+1) (x+y+z+2) (x,y,z) (x+1,y+1,z+1)=0 := by
    let s := ((x+y+z+1 : ℕ) : ℤ)
    obtain ⟨a,ha,hb,hc⟩ := adjacent_stratum_realized (K := K) s ⟨by omega,by omega⟩
      ((x:ℤ),(y:ℤ),(z:ℤ)) ⟨by positivity,by change 0 ≤ (y:ℤ); positivity,by change 0 ≤ (z:ℤ); positivity⟩
      (by simp [s,tripleTotal])
    have h := hzero a
    unfold signedOrbitValue at h
    rw [ha,hb,hc,mixed_same s x y z (by omega) (by omega) (by omega),
      mixed_succ s x y z (by omega) (by omega) (by omega)] at h
    have he : s+1 = ((x+y+z+2:ℕ):ℤ) := by dsimp [s]; ring
    rw [he] at h
    simpa only [s,Int.toNat_natCast] using h
  have haxis (l : ℕ) (hl : 0<l) (h : l<K) :
      trivialValue f g H₁ H₂ H₃ L₁ L₂ L₃ 0 l (K-l,0,0) (0,l,l)=0 ∧
      trivialValue f g H₁ H₂ H₃ L₁ L₂ L₃ 0 l (0,K-l,0) (l,0,l)=0 ∧
      trivialValue f g H₁ H₂ H₃ L₁ L₂ L₃ 0 l (0,0,K-l) (l,l,0)=0 := by
    have hi : 0 < (l:ℤ) ∧ (l:ℤ)<K := ⟨by omega,by omega⟩
    have hv : ((l:ℤ)%(K:ℤ)).toNat = l := by rw [Int.emod_eq_of_lt hi.1.le hi.2,Int.toNat_natCast]
    have hu : (-(l:ℤ)%(K:ℤ)).toNat = K-l := by
      rw [neg_residue _ hi]
      omega
    obtain ⟨a,ha,ta,da⟩ := axis_stratum_realized (l:ℤ) hi ((l:ℤ),0,0) (Or.inl rfl)
    obtain ⟨b,hb,tb,db⟩ := axis_stratum_realized (l:ℤ) hi (0,(l:ℤ),0) (Or.inr (Or.inl rfl))
    obtain ⟨c,hc,tc,dc⟩ := axis_stratum_realized (l:ℤ) hi (0,0,(l:ℤ)) (Or.inr (Or.inr rfl))
    have hA := hzero a
    have hB := hzero b
    have hC := hzero c
    unfold signedOrbitValue at hA hB hC
    rw [ha,ta,da] at hA
    rw [hb,tb,db] at hB
    rw [hc,tc,dc] at hC
    exact ⟨by simpa [mixedResidues,hu,hv] using hA,by simpa [mixedResidues,hu,hv] using hB,
      by simpa [mixedResidues,hu,hv] using hC⟩
  have hwrap : trivialValue f g H₁ H₂ H₃ L₁ L₂ L₃ 0 (K-1) (1,2,K-2) (0,1,K-3)=0 := by
    obtain ⟨a,ha,ht,hd⟩ := trivial_boundary_stratum hK
    have h := hzero a
    unfold signedOrbitValue at h
    rw [ha,ht,hd] at h
    have he : (((K:ℤ)-1).toNat)=K-1 := by omega
    have hm₁ : mixedResidues (K := K) 0 ((K:ℤ)-1,(K:ℤ)-2,2)=(1,2,K-2) := by
      simp only [mixedResidues,zero_sub]
      rw [neg_residue _ (by omega : 0 < (K:ℤ)-1 ∧ (K:ℤ)-1<K),
        neg_residue _ (by omega : 0 < (K:ℤ)-2 ∧ (K:ℤ)-2<K),
        neg_residue _ (by omega : 0 < (2:ℤ) ∧ (2:ℤ)<K)]
      congr <;> omega
    have hm₂ : mixedResidues (K := K) ((K:ℤ)-1) ((K:ℤ)-1,(K:ℤ)-2,2)=(0,1,K-3) := by
      rw [mixedResidues_of_box _ _ (by change 0≤(K:ℤ)-1-((K:ℤ)-1) ∧ _; omega)
        (by change 0≤(K:ℤ)-1-((K:ℤ)-2) ∧ (K:ℤ)-1-((K:ℤ)-2)<K; omega)
        (by change 0≤(K:ℤ)-1-2 ∧ (K:ℤ)-1-2<K; omega)]
      simp only [Prod.mk.injEq]
      constructor
      · omega
      · constructor <;> omega
    simpa only [he,hm₁,hm₂,Int.toNat_zero] using h
  obtain ⟨c,hc⟩ := trivialScalarKernel K hK f g H₁ H₂ H₃ L₁ L₂ L₃ hd hadj haxis hwrap
  refine ⟨c,fun a => ?_⟩
  have hK' : 0 < (K:ℤ) := by omega
  obtain ⟨hs,ht,_,_,_⟩ := residue_range (by omega : 0<K) a
  have hm (u : ℤ) : (u%(K:ℤ)).toNat<K := by
    have he := Int.emod_lt_of_pos u hK'
    omega
  exact hc _ _ _ _ (by omega) (by omega) (hm _) (hm _) (hm _) (hm _) (hm _) (hm _)
