module

public import Nematic.EndpointBBound
public import Nematic.RightBandBound
public import Nematic.WireStar
public import Nematic.Transport

/-!
# An independent endpoint estimate from the right-hand certificate
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic

namespace Region

open Diagram

theorem quarter_bound {c d B I L R : ℝ}
    (hx : 5*c+3*d ≤ 7/6 ∧ 5*c-3*d ≤ 2/3)
    (hw : 7600907576/10000000000 + (1/4)*(2045138068/10000000000) ≤ 5*c + 3*(1/4)*d)
    (ha : 8 * (Spectral.Enclosure.scale:ℝ) * (((1:ℤ):ℝ) - ↑(4:ℤ)*(1/4)) * R ≤
      EndpointB.claim.bound EndpointB.correction (1/4) c d B I L) :
    631/50000 ≤ 20*B := by
  norm_num [Mask.Claim.bound,Mask.Claim.line,Mask.Edge.val,Mask.Cost.val,
    Mask.Correction.val,Spectral.Enclosure.scale,EndpointB.claim,EndpointB.correction] at ha
  linarith only [ha,hw,hx.1,hx.2]

theorem quarter : TerminalOrder := by
  intro J K hk he ω h
  obtain ⟨_,hm,ht,_⟩ := Response.normalized_ground hk (by linarith) (by linarith) h
  obtain ⟨ν,hn,hs,hr⟩ := PointGroup.symmetric_minimum hm
  have hw := Quilt.RightBand.gain ht hn hs
  have hb := EndpointB.lower hn ht (by linarith) hs
  have eh : 1+2*(J/K) = 1/4 := by linarith
  rw [eh] at hw hb
  rw [← hr]
  simpa only [mul_div_cancel₀ _ (show (20:ℝ) ≠ 0 by norm_num)] using
    quarter_bound (star_corr hn.1 hs) hw hb

end Region

end Nematic
