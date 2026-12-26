module

public import Nematic.EndpointCAux

/-!
# Multiplicities of the square representations
-/

@[expose] public section
noncomputable section

namespace Nematic.EndpointC

open Batch Radix Crate Diagram.Square

set_option maxHeartbeats 0
set_option maxRecDepth 16384

def dims : Heights := ⟨fun (b,c) => if b then (if c then 260 else 271) else if c then 299 else 312,572⟩

end Nematic.EndpointC
