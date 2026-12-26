module

public import Nematic.MaskBonds
public import Nematic.BatchFee

/-!
# An affine inequality from the infrared bound and local diagram costs
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Mask

open Finset Spectral

open Batch
open Enclosure (scale)

structure Claim where
  edge : Edge
  cost : Cost
  zero : ℤ
  loss : ℕ

def Claim.line (a : Claim) (e c d B : ℝ) :=
  8 * (scale:ℝ) * (a.edge.val c d + (a.loss:ℝ)) +
    15 * a.cost.val ((1-e)/2*(c-d)) ((1+e)/2*(c+d)) +
    240 * (scale:ℝ) * (a.zero:ℝ) * B

def Claim.target (a : Claim) (p : Test) : Account :=
  a.edge.account ++ terms p.overlap

def Claim.valid (a : Claim) (p : Test) :=
  decide (permitted p ∧ Mask.valid p.overlap ∧ a.cost = tab p ∧ a.zero = mass p.overlap ∧
    0 ≤ mass p.overlap)

variable {J : ℝ} {ω : State} {v : ℕ → ℝ} {k w b : ℕ} {a : Claim} {p : Test}

theorem target_eq (ht : TI ω) (hs : PointGroup.Symmetric ω) (hv : Reads ω k v)
    (hk : 2 ≤ k) (ha : a.valid p = true) :
    cash v (a.target p) =
      a.edge.val (cBond ω false) (dBond ω false) + 30 * eval (qCorr ω 0) p.overlap := by
  simp only [Claim.valid,decide_eq_true_eq] at ha
  rw [Claim.target,cash_append,Edge.cash_eq ht hv hk,terms_eq ht hs hv hk ha.2.1]

theorem Claim.combine (h : Minimizes J 1 ω) (ht : 0 ≤ 1+2*J) (hu : 0 ≤ -J)
    (hs : PointGroup.Symmetric ω) (hv : Reads ω k v) (hk : 2 ≤ k)
    (hp : Admissible p) (ha : a.valid p = true)
    (hz : 0 ≤ cash v (a.target p) + a.loss) :
    0 ≤ a.line (1+2*J) (cBond ω false) (dBond ω false) (bragg ω/20) := by
  rw [target_eq h.1 hs hv hk ha] at hz
  simp only [Claim.valid,decide_eq_true_eq] at ha
  obtain ⟨hv,_,hc,hn,hm⟩ := ha
  have he := certified h ht hu hs hp hv hm
  rw [Claim.line,hc,hn,show (1-(1+2*J))/2=-J by ring,show (1+(1+2*J))/2=1+J by ring]
  unfold lowCoeff highCoeff at he
  linarith only [he,mul_nonneg (Nat.cast_nonneg (α:=ℝ) scale) hz]

theorem Claim.verify (h : Minimizes J 1 ω) (ht : 0 ≤ 1+2*J) (hu : 0 ≤ -J)
    (hs : PointGroup.Symmetric ω) (hv : Reads ω k v) (hk : 2 ≤ k)
    {x pos neg : Radix.Panel} {d m : ℕ} {s : Radix.Sorting}
    (hp : Admissible p) (ha : a.valid p = true)
    (hr : Account.ok w b (a.target p) = true)
    (hf : within w b d m a.loss pos neg = true)
    (hz : x.check w b ((pack w b (a.target p)).link w (pos.link w (neg.opposite w b))) s = true)
    (hx : 0 ≤ x.cost w b v) :
    0 ≤ a.line (1+2*J) (cBond ω false) (dBond ω false) (bragg ω/20) := by
  have he := reserve h.1.1 hv hf hz hx
  rw [paid v hr] at he
  exact combine h ht hu hs hv hk hp ha he

end Nematic.Mask
