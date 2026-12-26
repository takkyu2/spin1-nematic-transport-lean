module

public import Nematic.EndpointBAux

/-!
# Short integer filters
-/

@[expose] public section
noncomputable section

namespace Nematic.EndpointB

open Batch Radix

set_option maxHeartbeats 0
set_option maxRecDepth 16384

def readWave : ℕ → ℕ → Mask.Wave
 | 0,_ => []
 | n+1,u => (((u%32:ℕ)-16,(u/32%32:ℕ)-16),((u >>> 10) % (1 <<< 106) : ℕ)-(2:ℤ)^105) ::
   readWave n (u >>> 116)

end Nematic.EndpointB
