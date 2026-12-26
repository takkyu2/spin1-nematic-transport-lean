module

public import Nematic.EndpointBAux

/-!
# Multiplicities of the square representations
-/

@[expose] public section
noncomputable section

namespace Nematic.EndpointB

open Batch Radix Crate Diagram.Square

set_option maxHeartbeats 0
set_option maxRecDepth 16384

def dims : Heights := ⟨fun (b,c) => if b then (if c then 328 else 348) else if c then 378 else 397,734⟩

end Nematic.EndpointB
