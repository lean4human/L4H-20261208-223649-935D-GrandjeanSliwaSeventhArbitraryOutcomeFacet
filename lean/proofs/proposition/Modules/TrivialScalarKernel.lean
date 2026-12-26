import TrivialResidual

open SliwaSeventhFacet

def SliwaSeventhFacet.trivialValue {F : Type*} [Add F]
    (f g H₁ H₂ H₃ L₁ L₂ L₃ : ℕ → F) (s t : ℕ) (u v : ℕ × ℕ × ℕ) : F :=
  f s + g t + (H₁ u.1+H₂ u.2.1+H₃ u.2.2) + (L₁ v.1+L₂ v.2.1+L₃ v.2.2)

def SliwaSeventhFacet.trivialSlack {F : Type*} [Field F]
    (K s t : ℕ) (u v : ℕ × ℕ × ℕ) : F :=
  ((u.1:F)+(u.2.1:F)+(u.2.2:F)+(v.1:F)+(v.2.1:F)+(v.2.2:F)) -
    (s:F)-(t:F)+(K:F)*((if t=0 then 1 else 0)-(if s=0 then 1 else 0))

/-- The four families of scalar equations in the trivial sector leave exactly the slack line. -/
theorem SliwaSeventhFacet.trivialScalarKernel {F : Type*} [Field F] [CharZero F]
    (K : ℕ) (hK : 5 ≤ K) (f g H₁ H₂ H₃ L₁ L₂ L₃ : ℕ → F)
    (hdiag : ∀ x y z, x+y+z < K →
      trivialValue f g H₁ H₂ H₃ L₁ L₂ L₃ (x+y+z) (x+y+z) (x,y,z) (x,y,z)=0)
    (hadj : ∀ x y z, x+y+z ≤ K-3 →
      trivialValue f g H₁ H₂ H₃ L₁ L₂ L₃ (x+y+z+1) (x+y+z+2) (x,y,z) (x+1,y+1,z+1)=0)
    (haxis : ∀ l, 0 < l → l < K →
      trivialValue f g H₁ H₂ H₃ L₁ L₂ L₃ 0 l (K-l,0,0) (0,l,l)=0 ∧
      trivialValue f g H₁ H₂ H₃ L₁ L₂ L₃ 0 l (0,K-l,0) (l,0,l)=0 ∧
      trivialValue f g H₁ H₂ H₃ L₁ L₂ L₃ 0 l (0,0,K-l) (l,l,0)=0)
    (hwrap : trivialValue f g H₁ H₂ H₃ L₁ L₂ L₃ 0 (K-1) (1,2,K-2) (0,1,K-3)=0) :
    ∃ c : F, ∀ s t (u v : ℕ × ℕ × ℕ), s < K → t < K →
      u.1 < K → u.2.1 < K → u.2.2 < K → v.1 < K → v.2.1 < K → v.2.2 < K →
      trivialValue f g H₁ H₂ H₃ L₁ L₂ L₃ s t u v = c*trivialSlack K s t u v := by
  let S₁ (x : ℕ) := H₁ x+L₁ x
  let S₂ (x : ℕ) := H₂ x+L₂ x
  let S₃ (x : ℕ) := H₃ x+L₃ x
  have hsum (x y z : ℕ) (h : x+y+z ≤ K-1) :
      S₁ x+S₂ y+S₃ z= -f (x+y+z)-g (x+y+z) := by
    have hh := hdiag x y z (by omega)
    change f (x+y+z)+g (x+y+z)+(H₁ x+H₂ y+H₃ z)+(L₁ x+L₂ y+L₃ z)=0 at hh
    dsimp [S₁,S₂,S₃]
    linear_combination hh
  obtain ⟨b,hs⟩ := three_summands_affine S₁ S₂ S₃ (fun x => -f x-g x) (K-1) hsum
  let c := b/2
  let H (V : ℕ → F) (x : ℕ) := V x-V 0-c*(x:F)
  let f' (s : ℕ) := f s+c*(s:F)+c*(K:F)*(if s=0 then 1 else 0)
  let g' (t : ℕ) := g t+c*(t:F)-c*(K:F)*(if t=0 then 1 else 0)+S₁ 0+S₂ 0+S₃ 0
  have hpair (x : ℕ) (hx : x<K) :
      H L₁ x = -H H₁ x ∧ H L₂ x = -H H₂ x ∧ H L₃ x = -H H₃ x := by
    obtain ⟨h₁,h₂,h₃⟩ := hs x (by omega)
    dsimp [S₁,S₂,S₃] at h₁ h₂ h₃
    dsimp [H,c]
    exact ⟨by linear_combination h₁,by linear_combination h₂,by linear_combination h₃⟩
  have hF (s : ℕ) (hs' : s<K) : g' s = -f' s := by
    have hh := hsum s 0 0 (by omega)
    simp only [Nat.add_zero] at hh
    rw [(hs s (by omega)).1] at hh
    dsimp [g',f',c]
    linear_combination hh
  have hnorm (s t : ℕ) (u v : ℕ × ℕ × ℕ) (ht : t<K)
      (h₁ : v.1<K) (h₂ : v.2.1<K) (h₃ : v.2.2<K) :
      trivialValue f g H₁ H₂ H₃ L₁ L₂ L₃ s t u v - c*trivialSlack K s t u v =
        f' s-f' t+(H H₁ u.1-H H₁ v.1)+(H H₂ u.2.1-H H₂ v.2.1)+(H H₃ u.2.2-H H₃ v.2.2) := by
    have he : trivialValue f g H₁ H₂ H₃ L₁ L₂ L₃ s t u v - c*trivialSlack K s t u v =
        trivialValue f' g' (H H₁) (H H₂) (H H₃) (H L₁) (H L₂) (H L₃) s t u v := by
      unfold trivialValue trivialSlack
      dsimp [f',g',H,S₁,S₂,S₃]
      ring
    rw [he]
    unfold trivialValue
    rw [hF t ht,(hpair _ h₁).1,(hpair _ h₂).2.1,(hpair _ h₃).2.2]
    ring
  have hn (V : ℕ → F) : H V 0=0 := by simp [H]
  have hstep (x y z : ℕ) (h : x+y+z≤K-3) :
      f' (x+y+z+1)-f' (x+y+z+2)+(H H₁ x-H H₁ (x+1))+(H H₂ y-H H₂ (y+1))+
        (H H₃ z-H H₃ (z+1))=0 := by
    have hh := hnorm (x+y+z+1) (x+y+z+2) (x,y,z) (x+1,y+1,z+1)
      (by omega) (by change x+1<K; omega) (by change y+1<K; omega) (by change z+1<K; omega)
    have hz : trivialSlack (F := F) K (x+y+z+1) (x+y+z+2) (x,y,z) (x+1,y+1,z+1) = 0 := by
      unfold trivialSlack
      simp only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,show x+y+z+1 ≠ 0 by omega,
        show x+y+z+2 ≠ 0 by omega,ite_false]
      ring
    rw [hadj x y z h,hz,mul_zero,sub_zero] at hh
    exact hh.symm
  have hax (l : ℕ) (hl : 0<l) (h : l<K) :
      f' l-f' 0=H H₁ (K-l)-H H₂ l-H H₃ l ∧
      f' l-f' 0=H H₂ (K-l)-H H₁ l-H H₃ l ∧
      f' l-f' 0=H H₃ (K-l)-H H₁ l-H H₂ l := by
    have ha := hnorm 0 l (K-l,0,0) (0,l,l) h (by omega) h h
    have hb := hnorm 0 l (0,K-l,0) (l,0,l) h h (by change 0<K; omega) h
    have hc := hnorm 0 l (0,0,K-l) (l,l,0) h h h (by change 0<K; omega)
    obtain ⟨h₁,h₂,h₃⟩ := haxis l hl h
    rw [h₁] at ha
    rw [h₂] at hb
    rw [h₃] at hc
    simp [trivialSlack,hl.ne',Nat.cast_sub h.le,hn] at ha hb hc
    exact ⟨by linear_combination ha,by linear_combination hb,by linear_combination hc⟩
  have hw := hnorm 0 (K-1) (1,2,K-2) (0,1,K-3) (by omega) (by change 0<K; omega) (by change 1<K; omega) (by change K-3<K; omega)
  have hwz : trivialSlack (F := F) K 0 (K-1) (1,2,K-2) (0,1,K-3)=0 := by
    simp [trivialSlack,Nat.cast_sub (by omega : 1≤K),Nat.cast_sub (by omega : 2≤K),
      Nat.cast_sub (by omega : 3≤K),show K-1≠0 by omega]
    ring
  rw [hwrap,hwz,mul_zero,sub_zero] at hw
  have hz := trivialResidual_zero K hK f' (H H₁) (H H₂) (H H₃) (hn _) (hn _) (hn _)
    hstep hax hw.symm
  refine ⟨c,?_⟩
  intro s t u v hs' ht u₁ u₂ u₃ v₁ v₂ v₃
  have hh := hnorm s t u v ht v₁ v₂ v₃
  rw [hz.1 s hs',hz.1 t ht,(hz.2 _ u₁).1,(hz.2 _ v₁).1,(hz.2 _ u₂).2.1,(hz.2 _ v₂).2.1,
    (hz.2 _ u₃).2.2,(hz.2 _ v₃).2.2] at hh
  simpa using sub_eq_zero.mp (by simpa using hh)
