module

public import Nematic.BeamDeck
public import Nematic.MaskLedger
public import Nematic.BatchTolerance

/-!
# Additional homogeneous stationarity constraints in a positivity certificate
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Beam

open Radix Diagram Batch Finset


open Mask Diagram.Square

variable {w b p k n d : ℕ} {ω : State} {v : ℕ → ℝ} {J : ℝ}
  {s q : ℤ} {D : Deck d}

def readyDeck (w b p k n : ℕ) (s q : ℤ) (D : Deck d) (a : Rack) (r : Sorting) :=
  decide (0<p ∧ p+9 ≤ b ∧ b+16*(k+1) ≤ w ∧ |q-s| ≤ 256 ∧ |-(q+s)| ≤ 256) &&
    D.ok p b k && (D.pay w b p k s q).check w b (spread w n a) r

def Bills (v : ℕ → ℝ) (w b n : ℕ) (a : Rack) (u z : ℝ) :=
  (spread w n a).cost w b v = u * z

theorem submit (h : Minimizes J 1 ω) (ht : 0 ≤ 1+2*J) (hu : 0 ≤ -J)
    (hs : PointGroup.Symmetric ω) (hv : Reads ω k v)
    {a : Rack} {r : Sorting} (hz : readyDeck w b p k n s q D a r = true) :
    Bills v w b n a ((q:ℝ)-s*(1+2*J)) (D.drift p ω) := by
  simp only [readyDeck,Bool.and_eq_true,decide_eq_true_eq] at hz
  obtain ⟨⟨⟨hp,hb,hw,hl,hr⟩,hd⟩,ha⟩ := hz
  rw [Bills,← Panel.checked _ ha v]
  exact Deck.pay_eq h ht hu hs hv hp hb hw hd hl hr

theorem Bills.joint {a c : Rack} {u y z : ℝ} (ha : Bills v w b n a u y)
    (hc : Bills v w b n c u z) : Bills v w b n (couple w a c) u (y+z) := by
  rw [Bills,couple_cost,ha,hc,mul_add]

def cleared (w b p k n : ℕ) (D : Deck d) (a : Rack) (r : Sorting) (s q : ℤ) :=
  decide (0<p ∧ p+9 ≤ b ∧ b+16*(k+1) ≤ w ∧ |q-s| ≤ 256 ∧ |-(q+s)| ≤ 256) &&
    (D.pay w b p k s q).check w b (spread w n a) r

theorem present (h : Minimizes J 1 ω) (ht : 0 ≤ 1+2*J) (hu : 0 ≤ -J)
    (hs : PointGroup.Symmetric ω) (hv : Reads ω k v)
    {a : Rack} {r : Sorting} (hd : D.ok p b k = true)
    (hz : cleared w b p k n D a r s q = true) :
    Bills v w b n a ((q:ℝ)-s*(1+2*J)) (D.drift p ω) := by
  rw [cleared,Bool.and_eq_true] at hz
  exact submit h ht hu hs hv (r:=r) (by rw [readyDeck,hz.1,hd,hz.2]; rfl)

open Spectral.Enclosure (scale)

theorem settle {budget : ℕ} {x c y : Rack} {a : Claim} {f : Mask.Test}
    {r : Correction} {o : Sorting} {z : ℝ}
    (h : Minimizes J 1 ω) (ht : 0 ≤ 1+2*J) (hu : 0 ≤ -J)
    (hs : PointGroup.Symmetric ω) (hv : Reads ω 5 v)
    (hp : Admissible f) (ha : a.valid f = true)
    (hl : a.loss = n*budget) (hr : Account.ok w b (a.adjust r f) = true)
    (hy : (pack w b (a.adjust r f)).check w b (spread w n y) o = true)
    (hx : 0 ≤ (spread w n x).cost w b v)
    (hc : z ≤ (spread w n c).cost w b v)
    (hz : ∀ i<n, Limits v w b budget (couple w x c) y i) :
    8 * (scale:ℝ) * z ≤ a.bound r (1+2*J) (cBond ω false) (dBond ω false) (bragg ω/20)
      (straight.drift ω) (bent.drift ω) := by
  have hb : 0 ≤ cash v (a.adjust r f) + a.loss - z := by
    have hh := Finset.sum_le_sum (s:=range n) fun i hi => hz i (mem_range.mp hi)
    simp only [sum_add_distrib,← spread_cost,couple_cost,
      sum_const,card_range,nsmul_eq_mul] at hh
    rw [hl,← paid v hr,Panel.checked _ hy v,Nat.cast_mul]
    exact sub_nonneg.mpr ((le_add_of_nonneg_of_le hx hc).trans hh)
  rw [Claim.adjust,cash_append,cash_append,bent.price h ht hu hs hv bent_ok,
    straight.price h ht hu hs hv straight_ok,target_eq h.1 hs hv (by decide) ha] at hb
  push_cast at hb
  simp only [Claim.valid,decide_eq_true_eq] at ha
  obtain ⟨hv,_,hf,hn,hm⟩ := ha
  have he := certified h ht hu hs hp hv hm
  rw [Claim.bound,Claim.line,hf,hn,show (1-(1+2*J))/2=-J by ring,
    show (1+(1+2*J))/2=1+J by ring,Correction.val]
  unfold lowCoeff highCoeff at he
  linarith only [he,mul_nonneg (Nat.cast_nonneg (α:=ℝ) scale) hb]

end Nematic.Beam
