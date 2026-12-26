module

public import Nematic.MainWindow
public import Nematic.Observable

/-!
# Order, transport, and loop bounds on one interval
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic

theorem Region.broad : BroadOrder := Region.refined.base (by norm_num)

theorem Region.observable : ObservableBounds :=
  Loops.observable_of_bragg (by norm_num) Region.refined

end Nematic
