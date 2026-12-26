module

public import Nematic.EndpointBRun0
public import Nematic.EndpointBRun1
public import Nematic.EndpointBRun2
public import Nematic.EndpointBRun3
public import Nematic.EndpointBRun4
public import Nematic.EndpointBRun5
public import Nematic.EndpointBRun6
public import Nematic.EndpointBRun7
public import Nematic.EndpointBRun8
public import Nematic.EndpointBRun9
public import Nematic.EndpointBRun10
public import Nematic.EndpointBRun11
public import Nematic.EndpointBRun12

/-!
# Sum of the stationary corrections
-/

@[expose] public section
noncomputable section

namespace Nematic.EndpointB

open Batch Beam

set_option maxHeartbeats 0
set_option maxRecDepth 16384

def charge : Rack := (couple 256 (couple 256 (couple 256 (couple 256 (couple 256 (couple 256 (couple 256 (couple 256 (couple 256 (couple 256 (couple 256 (couple 256 rD0 rD1) rD2) rD3) rD4) rD5) rD6) rD7) rD8) rD9) rD10) rD11) rD12)
def drift (ω : State) : ℝ := ((((((((((((D0.drift 91 ω + D1.drift 91 ω) + D2.drift 91 ω) + D3.drift 91 ω) + D4.drift 91 ω) + D5.drift 91 ω) + D6.drift 91 ω) + D7.drift 91 ω) + D8.drift 91 ω) + D9.drift 91 ω) + D10.drift 91 ω) + D11.drift 91 ω) + D12.drift 91 ω)
theorem account {J : ℝ} {ω : State} {v : ℕ → ℝ}
    (h : Minimizes J 1 ω) (ht : 0 ≤ 1+2*J) (hu : 0 ≤ -J)
    (hs : PointGroup.Symmetric ω) (hv : Reads ω 7 v) : Bills v 256 128 384 charge ((1:ℤ)-(↑(4:ℤ):ℝ)*(1+2*J)) (drift ω) :=
  (((((((((((((present h ht hu hs hv readyD0 sentD0).joint (present h ht hu hs hv readyD1 sentD1)).joint (present h ht hu hs hv readyD2 sentD2)).joint (present h ht hu hs hv readyD3 sentD3)).joint (present h ht hu hs hv readyD4 sentD4)).joint (present h ht hu hs hv readyD5 sentD5)).joint (present h ht hu hs hv readyD6 sentD6)).joint (present h ht hu hs hv readyD7 sentD7)).joint (present h ht hu hs hv readyD8 sentD8)).joint (present h ht hu hs hv readyD9 sentD9)).joint (present h ht hu hs hv readyD10 sentD10)).joint (present h ht hu hs hv readyD11 sentD11)).joint (present h ht hu hs hv readyD12 sentD12))

end Nematic.EndpointB
