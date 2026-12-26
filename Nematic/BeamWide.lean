module

public import Nematic.BeamLedger

/-!
# Stationary corrections for keys of length seven
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Beam

open Radix Diagram Batch Finset

open Mask
variable {w b n : ℕ} {ω : State} {v : ℕ → ℝ} {J : ℝ}

theorem straight_ok₇ : straight.ok 7 = true := by decide +kernel
theorem bent_ok₇ : bent.ok 7 = true := by decide +kernel

open Spectral.Enclosure (scale)

theorem settle₇ {budget : ℕ} {x c y : Rack} {a : Claim} {f : Mask.Test}
    {r : Correction} {o : Sorting} {z : ℝ}
    (h : Minimizes J 1 ω) (ht : 0 ≤ 1+2*J) (hu : 0 ≤ -J)
    (hs : PointGroup.Symmetric ω) (hv : Reads ω 7 v)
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
  rw [Claim.adjust,cash_append,cash_append,bent.price h ht hu hs hv bent_ok₇,
    straight.price h ht hu hs hv straight_ok₇,target_eq h.1 hs hv (by decide) ha] at hb
  push_cast at hb
  simp only [Claim.valid,decide_eq_true_eq] at ha
  obtain ⟨hv,_,hf,hn,hm⟩ := ha
  have he := certified h ht hu hs hp hv hm
  rw [Claim.bound,Claim.line,hf,hn,show (1-(1+2*J))/2=-J by ring,
    show (1+(1+2*J))/2=1+J by ring,Correction.val]
  unfold lowCoeff highCoeff at he
  linarith only [he,mul_nonneg (Nat.cast_nonneg (α:=ℝ) scale) hb]

end Nematic.Beam
