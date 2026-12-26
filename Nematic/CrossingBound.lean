module

public import Nematic.CrossingChecks
public import Nematic.CrossingBody
public import Nematic.CrossingArm0
public import Nematic.CrossingArm1
public import Nematic.CrossingRow0
public import Nematic.CrossingRow1
public import Nematic.CrossingStep0
public import Nematic.CrossingStep1
public import Nematic.CrossingStep2
public import Nematic.CrossingStep3

/-!
# Certified strip tensor, Crossing — Bound
-/

@[expose] public section
noncomputable section

namespace Nematic.Quilt.Crossing
open Crate Crate.Shape

set_option maxHeartbeats 0
set_option maxRecDepth 16384

theorem ledger : state.LedgerOK legs := bool_pair testArm0 testArm1

theorem valid : page.Valid state :=
  Book.validate ledger (bool_pair widthfalse widthtrue)
    testBody (bool_pair testRow0 testRow1) middle (bool_pair borderfalse bordertrue)

theorem charges : ∀ j v f s, bill j v f s = page.item gate (Book.denom state) j v f s := by
  intro j
  fin_cases j
  · exact cost0
  · exact cost1
  · exact cost2
  · exact cost3

theorem gain {J : ℝ} (hj : 0 ≤ 1+2*J) {ω : State} (hm : Minimizes J 1 ω)
    (hx : PointGroup.Symmetric ω) :
    7630887447/10000000000 + (1+2*J)*(1860192287/10000000000) ≤
      5*cBond ω false + 3*(1+2*J)*dBond ω false := by
  have h := Book.grant (Bank.exact_of_check ledger reset) valid yes charges paid hj hm hx
  norm_num only [claim, Int.cast_ofNat] at h ⊢
  exact h

end Nematic.Quilt.Crossing
