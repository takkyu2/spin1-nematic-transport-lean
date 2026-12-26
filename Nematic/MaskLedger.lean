module

public import Nematic.BatchAudit
public import Nematic.WireRows
public import Nematic.MaskLimit
public import Nematic.MaskPixel

/-!
# Combining a Gram ledger with two affine stationary corrections
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Mask

open Finset Spectral

open Batch Radix
open Diagram (straight bent straight_ok bent_ok)
open Enclosure (scale)

structure Correction where
  s₁ : ℤ
  q₁ : ℤ
  s₂ : ℤ
  q₂ : ℤ

def Correction.val (r : Correction) (e I L : ℝ) :=
  (r.s₁*e-r.q₁) * I + (r.s₂*e-r.q₂) * L

def Claim.adjust (a : Claim) (r : Correction) (p : Test) :=
  a.target p ++ straight.charge (-r.s₁) (-r.q₁) ++ bent.charge (-r.s₂) (-r.q₂)

def Claim.bound (a : Claim) (r : Correction) (e c d B I L : ℝ) :=
  a.line e c d B + 8 * (scale:ℝ) * r.val e I L

variable {J : ℝ} {ω : State} {v : ℕ → ℝ} {w b : ℕ} {a : Claim} {p : Test}
  {r : Correction}

theorem Claim.ledger (h : Minimizes J 1 ω) (ht : 0 ≤ 1+2*J) (hu : 0 ≤ -J)
    (hs : PointGroup.Symmetric ω) (hv : Reads ω 5 v)
    (hp : Admissible p) (ha : a.valid p = true)
    (hz : 0 ≤ cash v (a.adjust r p) + a.loss) :
    0 ≤ a.bound r (1+2*J) (cBond ω false) (dBond ω false) (bragg ω/20)
      (straight.drift ω) (bent.drift ω) := by
  rw [adjust,cash_append,cash_append,bent.price h ht hu hs hv bent_ok,
    straight.price h ht hu hs hv straight_ok,target_eq h.1 hs hv (by decide) ha] at hz
  push_cast at hz
  simp only [Claim.valid,decide_eq_true_eq] at ha
  obtain ⟨hv,_,hc,hn,hm⟩ := ha
  have he := certified h ht hu hs hp hv hm
  rw [bound,Claim.line,hc,hn,show (1-(1+2*J))/2=-J by ring,
    show (1+(1+2*J))/2=1+J by ring,Correction.val]
  unfold lowCoeff highCoeff at he
  linarith only [he,mul_nonneg (Nat.cast_nonneg (α:=ℝ) scale) hz]

theorem settle {n budget : ℕ} {x c y : Rack} {s : Sorting}
    (h : Minimizes J 1 ω) (ht : 0 ≤ 1+2*J) (hu : 0 ≤ -J)
    (hs : PointGroup.Symmetric ω) (hv : Reads ω 5 v)
    (hp : Admissible p) (ha : a.valid p = true)
    (hl : a.loss = n*budget) (hr : Account.ok w b (a.adjust r p) = true)
    (hy : (pack w b (a.adjust r p)).check w b (spread w n y) s = true)
    (hx : 0 ≤ (spread w n x).cost w b v)
    (hc : 0 ≤ (spread w n c).cost w b v)
    (hz : ∀ i<n, Limits v w b budget (couple w x c) y i) :
    0 ≤ a.bound r (1+2*J) (cBond ω false) (dBond ω false) (bragg ω/20)
      (straight.drift ω) (bent.drift ω) := by
  apply Claim.ledger h ht hu hs hv hp ha
  rw [hl,← paid v hr,Panel.checked _ hy v]
  exact summarize hz hx hc

end Nematic.Mask
