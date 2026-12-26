import TrivialSlackBinding

open scoped BigOperators
open SliwaSeventhFacet

def SliwaSeventhFacet.cyclicObserve {K : ℕ} (m : Settings) (a : CyclicStrategy K) :
    ZMod K × ZMod K × ZMod K :=
  (a.1 m.1,a.2.1 m.2.1,a.2.2 m.2.2)

private def orient {K : ℕ} (x : Fin 2) (u : ZMod K) : ZMod K :=
  if x=0 then u else -u

private theorem orient_twice {K : ℕ} (x : Fin 2) (u : ZMod K) :
    orient x (orient x u)=u := by by_cases hx : x=0 <;> simp [orient,hx]

private def signedOutput {K : ℕ} (m : Settings) (o : ZMod K × ZMod K × ZMod K) : ZMod K :=
  orient m.1 o.1+orient m.2.1 o.2.1+orient m.2.2 o.2.2

private def shiftOutput {K : ℕ} (m : Settings) (h : Shift K) (o : ZMod K × ZMod K × ZMod K) :
    ZMod K × ZMod K × ZMod K :=
  (o.1+orient m.1 h.1,o.2.1+orient m.2.1 h.2,o.2.2+orient m.2.2 (-h.1-h.2))

private theorem shiftOutput_orbit {K : ℕ} (m : Settings) (o p : ZMod K × ZMod K × ZMod K)
    (h : signedOutput m o=signedOutput m p) : ∃ k : Shift K, shiftOutput m k o=p := by
  let k : Shift K := (orient m.1 (p.1-o.1),orient m.2.1 (p.2.1-o.2.1))
  refine ⟨k,Prod.ext ?_ (Prod.ext ?_ ?_)⟩
  · change o.1+orient m.1 (orient m.1 (p.1-o.1))=p.1
    rw [orient_twice]
    abel
  · change o.2.1+orient m.2.1 (orient m.2.1 (p.2.1-o.2.1))=p.2.1
    rw [orient_twice]
    abel
  · have he : -k.1-k.2 = orient m.2.2 (p.2.2-o.2.2) := by
      have ho (x : Fin 2) (u v : ZMod K) : orient x (u-v)=orient x u-orient x v := by
        by_cases hx : x=0 <;> simp [orient,hx,sub_eq_add_neg,add_comm]
      unfold k signedOutput at *
      simp only [ho]
      linear_combination h
    change o.2.2+orient m.2.2 (-k.1-k.2)=p.2.2
    rw [he,orient_twice]
    abel

private theorem shiftOutput_add {K : ℕ} (m : Settings) (h k : Shift K)
    (o : ZMod K × ZMod K × ZMod K) :
    shiftOutput m (h+k) o = shiftOutput m h (shiftOutput m k o) := by
  have ha (x : Fin 2) (u v : ZMod K) : orient x (u+v)=orient x u+orient x v := by
    by_cases hx : x=0 <;> simp [orient,hx,add_comm]
  have he : -(h+k).1-(h+k).2=(-h.1-h.2)+(-k.1-k.2) := by
    change -(h.1+k.1)-(h.2+k.2)=_
    abel
  unfold shiftOutput
  rw [he]
  simp only [Prod.fst_add,Prod.snd_add,ha,add_assoc]
  exact Prod.ext (by ac_rfl) (Prod.ext (by ac_rfl) (by ac_rfl))

private noncomputable def avgOutput {K : ℕ} [NeZero K] (m : Settings)
    (w : (ZMod K × ZMod K × ZMod K) → ℝ) (o : ZMod K × ZMod K × ZMod K) : ℝ :=
  ((K : ℝ)^2)⁻¹*∑ h : Shift K, w (shiftOutput m h o)

private theorem avgOutput_shift {K : ℕ} [NeZero K] (m : Settings)
    (w : (ZMod K × ZMod K × ZMod K) → ℝ) (o : ZMod K × ZMod K × ZMod K) (k : Shift K) :
    avgOutput m w (shiftOutput m k o)=avgOutput m w o := by
  unfold avgOutput
  simp only [← shiftOutput_add]
  congr 1
  exact Equiv.sum_comp (Equiv.addRight k) (fun h => w (shiftOutput m h o))

private noncomputable def avgBySum {K : ℕ} [NeZero K] (m : Settings)
    (w : (ZMod K × ZMod K × ZMod K) → ℝ) (z : ZMod K) : ℝ :=
  avgOutput m w (orient m.1 z,0,0)

private theorem avgOutput_bySum {K : ℕ} [NeZero K] (m : Settings)
    (w : (ZMod K × ZMod K × ZMod K) → ℝ) (o : ZMod K × ZMod K × ZMod K) :
    avgOutput m w o=avgBySum m w (signedOutput m o) := by
  let p : ZMod K × ZMod K × ZMod K := (orient m.1 (signedOutput m o),0,0)
  have he : signedOutput m o=signedOutput m p := by
    have hz (x : Fin 2) : orient x (0:ZMod K)=0 := by by_cases hx : x=0 <;> simp [orient,hx]
    change signedOutput m o = orient m.1 (orient m.1 (signedOutput m o))+orient m.2.1 0+orient m.2.2 0
    rw [orient_twice,hz,hz,add_zero,add_zero]
  obtain ⟨k,hk⟩ := shiftOutput_orbit m o p he
  exact (avgOutput_shift m w o k).symm.trans (congrArg (avgOutput m w) hk)

theorem SliwaSeventhFacet.invariant_evaluation_signed_sum {K : ℕ} [NeZero K]
    (w : Settings → (ZMod K × ZMod K × ZMod K) → ℝ)
    (hInv : ∀ h : Shift K, ∀ a : CyclicStrategy K,
      (∑ m : Settings, w m (cyclicObserve m (shiftCyclic h a))) = ∑ m : Settings, w m (cyclicObserve m a)) :
    ∃ ψ : Settings → ZMod K → ℝ, ∀ a : CyclicStrategy K,
      (∑ m : Settings, w m (cyclicObserve m a)) = ∑ m : Settings, ψ m (signedSettingSum m a) := by
  refine ⟨fun m => avgBySum m (w m),fun a => ?_⟩
  have hk : ((K : ℝ)^2) ≠ 0 := pow_ne_zero _ (NeZero.ne (K:ℝ))
  calc
    _ = ((K:ℝ)^2)⁻¹ * ∑ h : Shift K, ∑ m : Settings, w m (cyclicObserve m (shiftCyclic h a)) := by
      simp_rw [hInv]
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,ZMod.card, nsmul_eq_mul,Nat.cast_mul]
      rw [← pow_two,← mul_assoc,inv_mul_cancel₀ hk,one_mul]
    _ = ∑ m : Settings, avgOutput m (w m) (cyclicObserve m a) := by
      rw [Finset.sum_comm,Finset.mul_sum]
      rfl
    _ = _ := Finset.sum_congr rfl (fun m _ => avgOutput_bySum m _ _)
