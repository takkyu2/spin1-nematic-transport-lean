module

public import Nematic.QuiltView
public import Nematic.PointGroup

/-!
# Periodic boxes, surface cost and variational limit for the joined strips
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Quilt

open Strip

variable {D X : Type} [Fintype D] [Fintype X] {n r i : ℕ}
  {S : Source D} {m l : Table X} {p : ℕ → ℕ → Leg → X} {U : Channel Leg}
variable {L : ℕ}

def payoff (J K : ℝ) (f : Pair) : ℝ := K + ∑ a : C, ∑ b : C,
  (-J * (f (a,b) (b,a)).re + (K+J) * (f (a,b) (a,b)).re)

def View.unitGain (V : View) (G : Channel Leg) (J K : ℝ) (j : Phase) (a : Bool) : ℝ :=
  payoff J K (V.read G j a)

def View.total (V : View) (G : Channel Leg) (J K : ℝ) : ℝ :=
  ∑ j, ∑ a, V.unitGain G J K j a

theorem from_pair {x y : X} (J K : ℝ) {f : Pair} (hm : m ∈ ensembles X)
    (he : ∀ a b, m [(x,a),(y,b)] = f a b) : gain J K m x y = payoff J K f := by
  simp only [gain,payoff,ensemble_empty hm,Complex.one_re,mul_one,he]

theorem Joined.localGain {h : Stack S n m p} (g : Joined h U l)
    (J K : ℝ) {y : ℕ} (hy : y/4+1 < n) (hi : i < n) (a : Bool) :
    gain J K l (position p i y)
      (if a then position p i (y+1) else position p (i+1) y) =
      S.view.unitGain U J K (phase y) a :=
  from_pair J K g.valid (g.localRead hy hi a)

def place (p : ℕ → ℕ → Leg → X) (t : Phase) (x : Site L) := position p x.1.val (x.2.val + t.val)

theorem range_height (t : Phase) (x : Site L) :
    (x.2.val + t.val)/4+1 < L+8 := by
  have := x.2.val_lt
  have := t.isLt
  unfold Phase at *
  omega

def Stack.includeBox (h : Stack S (L+8) m p) (t : Phase) : Site L ↪ X where
  toFun := place p t
  inj' := by
    intro x y he
    have hx := range_height t x
    have hy := range_height t y
    have hi : x.1.val ≤ L+8 := by have := x.1.val_lt; omega
    have hj : y.1.val ≤ L+8 := by have := y.1.val_lt; omega
    have eq := h.disjoint (r:=(x.2.val+t.val)/4) (s:=(y.2.val+t.val)/4)
      (by omega) (by omega) hi hj (a:=which (phase (x.2.val+t.val)))
      (b:=which (phase (y.2.val+t.val))) he
    refine Prod.ext (ZMod.val_injective _ eq.2.1) (ZMod.val_injective _ ?_)
    have hw : Function.Injective which := by
      intro a b; fin_cases a <;> fin_cases b <;> decide
    have ht := congrArg Fin.val (hw eq.2.2)
    change (x.2.val+t.val)%4=(y.2.val+t.val)%4 at ht
    omega

omit [Fintype X] in
theorem place_forward (t : Phase) (x : Site L) (a : Bool) (h : ¬Nematic.seam L x a) :
    place p t (x + project L (step a)) =
      if a then position p x.1.val (x.2.val + t.val + 1)
      else position p (x.1.val+1) (x.2.val+t.val) := by
  cases a
  · have hx : x.1 ≠ last L := h
    simp [place,project,step,next_val _ hx]
  · have hx : x.2 ≠ last L := h
    simp [place,project,step,next_val _ hx,add_right_comm]

namespace Joined
variable {h : Stack S (L+8) m p} (g : Joined h U l)
include g

theorem boxEdge (J K : ℝ) (t : Phase) (x : Site L) (a : Bool) :
    S.view.unitGain U J K (phase (x.2.val+t.val)) a ≤
      gain J K (pull (h.includeBox t) l) x (x + project L (step a)) +
        if Nematic.seam L x a then 2 * bondBound J K else 0 := by
  let y := x.2.val+t.val
  let i := x.1.val
  have hi : i < L+8 := by have := x.1.val_lt; unfold i; omega
  rw [← g.localGain J K (range_height t x) hi a]
  change gain J K l (place p t x) _ ≤
    gain J K l (place p t x) (place p t (x + project L (step a))) + _
  by_cases hs : Nematic.seam L x a
  · rw [ite_eq_left hs]
    have hm := gain_bound (ensemble_bound g.valid) J K (place p t x)
    linarith only [(abs_le.mp (hm (place p t (x + project L (step a))))).1,
      (abs_le.mp (hm (if a then position p i (y+1) else position p (i+1) y))).2]
  · rw [place_forward t x a hs,ite_eq_right hs,add_zero]

theorem shiftedSum (J K : ℝ) (t : Phase) :
    (∑ x : Site L, ∑ a, S.view.unitGain U J K (phase (x.2.val+t.val)) a) ≤
      boxPressure J K L * volume L + 4 * bondBound J K * (L+3:ℝ) := by
  let q := pull (h.includeBox t) l
  have hv : q ∈ ensembles (Site L) :=
    ((show Rep l from ensemble_family g.valid).restrict (h.includeBox t)).normal
      (ensemble_empty g.valid)
  obtain ⟨_,_,hg⟩ := exists_ground J K (torus L).edges
  have hp := hg.2 q hv
  have hs := Finset.sum_le_sum (s:=Finset.univ) fun (x : Site L) _ => Finset.sum_le_sum (s:=Finset.univ) fun a _ => g.boxEdge J K t x a
  simp only [Finset.sum_add_distrib] at hs
  rw [Finset.sum_comm (f := fun x a => if Nematic.seam L x a then 2 * bondBound J K else 0),
    ← score_torus] at hs
  simp only [seam_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_bool,Nat.cast_ofNat] at hs
  rw [hg.price,div_mul_cancel₀ _ (volume_pos _).ne']
  unfold q at hp
  linarith only [hp,hs]

end Joined

theorem phase_shift (x : ℕ) (a : Phase) : phase (x+a.val) = phase x + a := by
  apply Fin.ext
  rw [Fin.val_add]
  change (x+a.val)%4 = (x%4+a.val)%4
  omega

theorem Source.estimate (S : Source D) (U : Channel Leg) (J K : ℝ) (L : ℕ) :
    S.view.total U J K / 4 ≤ boxPressure J K L + 4*bondBound J K/(L+3:ℝ) := by
  obtain ⟨X,_,m,p,h⟩ := S.stack (L+8)
  obtain ⟨l,g⟩ := h.layer U
  have ht := Finset.sum_le_sum (s:=Finset.univ) (fun t _ => g.shiftedSum J K t)
  have he (x : Site L) : (∑ t : Phase, ∑ a, S.view.unitGain U J K (phase (x.2.val+t.val)) a)
      = S.view.total U J K := by
    simp only [phase_shift]
    exact Equiv.sum_comp (Equiv.addLeft (phase x.2.val)) (fun y => ∑ a, S.view.unitGain U J K y a)
  rw [Finset.sum_comm] at ht
  simp only [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,show Fintype.card Phase = 4 by rfl,
    Nat.cast_ofNat,show (Fintype.card (Site L):ℝ) = volume L from rfl] at ht
  have hx : 4*bondBound J K/(L+3:ℝ)*volume L = 4*bondBound J K*(L+3:ℝ) := by
    rw [volume_eq]
    have hl : 0 < (L+3:ℝ) := by positivity
    field_simp
  apply le_of_mul_le_mul_right _ (volume_pos L)
  rw [add_mul,hx]
  linarith only [ht]

theorem Source.variational (S : Source D) (U : Channel Leg) {J K : ℝ} {ω : State}
    (h : Minimizes J K ω) : S.view.total U J K / 4 ≤ -densityEnergy J K ω := by
  have hh := ge_of_tendsto' ((box_pressure_limit J K).add (boundary_zero J K)) (S.estimate U J K)
  simpa only [h.pressure,neg_neg,add_zero] using hh

end Nematic.Quilt
