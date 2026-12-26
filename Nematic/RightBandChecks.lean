module

public import Nematic.RightBandData

/-!
# Certified strip tensor, RightBand — Checks
-/

@[expose] public section
noncomputable section

namespace Nematic.Quilt.RightBand
open Crate Crate.Shape

set_option maxHeartbeats 0
set_option maxRecDepth 16384

theorem yes : gate.test = true := by decide +kernel
theorem reset : state.check legs = true := by decide +kernel
theorem middle : page.bodyCheck state before = true := by decide +kernel
theorem paid : Book.invoice bill (Book.denom state) gate.N claim = true := by decide +kernel
theorem widthfalse : widths (Bank.ends legs false) 120 = true := by decide +kernel
theorem borderfalse : page.borderCheck state legs false = true := by decide +kernel
theorem widthtrue : widths (Bank.ends legs true) 120 = true := by decide +kernel
theorem bordertrue : page.borderCheck state legs true = true := by decide +kernel

end Nematic.Quilt.RightBand
