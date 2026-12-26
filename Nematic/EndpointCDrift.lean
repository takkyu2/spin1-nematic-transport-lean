module

public import Nematic.EndpointCRun0
public import Nematic.EndpointCRun1
public import Nematic.EndpointCRun2
public import Nematic.EndpointCRun3
public import Nematic.EndpointCRun4
public import Nematic.EndpointCRun5
public import Nematic.EndpointCRun6
public import Nematic.EndpointCRun7
public import Nematic.EndpointCRun8
public import Nematic.EndpointCRun9
public import Nematic.EndpointCRun10
public import Nematic.EndpointCRun11
public import Nematic.EndpointCRun12
public import Nematic.EndpointBDrift

/-!
# A price for the drift
-/

@[expose] public section
noncomputable section

namespace Nematic.EndpointC

open Batch Beam

set_option maxHeartbeats 0
set_option maxRecDepth 16384

def charge : Rack := (couple 256 (couple 256 (couple 256 (couple 256 (couple 256 (couple 256 (couple 256 (couple 256 (couple 256 (couple 256 (couple 256 (couple 256 rD0 rD1) rD2) rD3) rD4) rD5) rD6) rD7) rD8) rD9) rD10) rD11) rD12)
abbrev drift := EndpointB.drift
theorem account {J : ℝ} {ω : State} {v : ℕ → ℝ}
    (h : Minimizes J 1 ω) (ht : 0 ≤ 1+2*J) (hu : 0 ≤ -J)
    (hs : PointGroup.Symmetric ω) (hv : Reads ω 7 v) : Bills v 256 128 192 charge ((0:ℤ)-(↑(4:ℤ):ℝ)*(1+2*J)) (drift ω) :=
  (((((((((((((present h ht hu hs hv EndpointB.readyD0 sentD0).joint (present h ht hu hs hv EndpointB.readyD1 sentD1)).joint (present h ht hu hs hv EndpointB.readyD2 sentD2)).joint (present h ht hu hs hv EndpointB.readyD3 sentD3)).joint (present h ht hu hs hv EndpointB.readyD4 sentD4)).joint (present h ht hu hs hv EndpointB.readyD5 sentD5)).joint (present h ht hu hs hv EndpointB.readyD6 sentD6)).joint (present h ht hu hs hv EndpointB.readyD7 sentD7)).joint (present h ht hu hs hv EndpointB.readyD8 sentD8)).joint (present h ht hu hs hv EndpointB.readyD9 sentD9)).joint (present h ht hu hs hv EndpointB.readyD10 sentD10)).joint (present h ht hu hs hv EndpointB.readyD11 sentD11)).joint (present h ht hu hs hv EndpointB.readyD12 sentD12))

end Nematic.EndpointC
