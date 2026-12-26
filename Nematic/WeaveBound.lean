module

public import Nematic.WeaveChecks
public import Nematic.WeaveBody
public import Nematic.WeaveArm0
public import Nematic.WeaveArm1
public import Nematic.WeaveRow0
public import Nematic.WeaveRow1
public import Nematic.WeaveStep0
public import Nematic.WeaveStep1
public import Nematic.WeaveStep2
public import Nematic.WeaveStep3

/-!
# Certified strip tensor, Weave — Bound
-/

@[expose] public section
noncomputable section

namespace Nematic.Quilt.Weave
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
    7640213987/10000000000 + (1+2*J)*(1704874897/10000000000) ≤
      5*cBond ω false + 3*(1+2*J)*dBond ω false := by
  have h := Book.grant (Bank.exact_of_check ledger reset) valid yes charges paid hj hm hx
  norm_num only [claim, Int.cast_ofNat] at h
  exact h

end Nematic.Quilt.Weave
