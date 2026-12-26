module
public import Nematic.BeamWide

public import Nematic.BatchTriangle

/-!
# Integer notation for the certificate
-/

@[expose] public section
noncomputable section

namespace Nematic.EndpointB

open Batch Radix

set_option maxHeartbeats 0
set_option maxRecDepth 16384

def join (h x y : Nat) := (x <<< h) ||| y
def yesBits {d : Nat} (x : Nat) := (Data.mk (n:=2^d) (widen d 1 16 x)).same (Data.num _ 1)
def chips {d : Nat} (b z x : Nat) : Data (2^d) := ⟨widen d b 16 x + splash 16 (2^d) z⟩

end Nematic.EndpointB
