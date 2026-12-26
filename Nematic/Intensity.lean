module

public import Nematic.Model

/-!
# Connecting the strengthened estimate to the original interval claim
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic

theorem orderFloor_min {s : ℝ} (hs : 0 ≤ s) : 1/80 ≤ orderFloor s := by
  unfold orderFloor
  linarith [sq_nonneg s]

theorem RefinedThrough.base {u : ℝ} (h : RefinedThrough u) (hu : u ≤ -3/8) :
    OrderedThrough u := by
  intro J K hk hl ht ω hω s
  have hs : 0 ≤ s := by unfold s; linarith
  apply le_trans _ (h J K hk hl ht ω hω)
  change 1/250 + 4/25 * (s+s^2) ≤ orderFloor s
  unfold orderFloor
  linarith [sq_nonneg s,sq_nonneg (1-s)]

end Nematic
