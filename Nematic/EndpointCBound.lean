module

public import Nematic.EndpointCCheck0
public import Nematic.EndpointCCheck8
public import Nematic.EndpointCCheck16
public import Nematic.EndpointCCheck24
public import Nematic.EndpointCCheck32
public import Nematic.EndpointCCheck40
public import Nematic.EndpointCCheck48
public import Nematic.EndpointCCheck56
public import Nematic.EndpointCCheck64
public import Nematic.EndpointCCheck72
public import Nematic.EndpointCCheck80
public import Nematic.EndpointCCheck88
public import Nematic.EndpointCCheck96
public import Nematic.EndpointCCheck104
public import Nematic.EndpointCCheck112
public import Nematic.EndpointCCheck120
public import Nematic.EndpointCCheck128
public import Nematic.EndpointCCheck136
public import Nematic.EndpointCCheck144
public import Nematic.EndpointCCheck152
public import Nematic.EndpointCCheck160
public import Nematic.EndpointCCheck168
public import Nematic.EndpointCCheck176
public import Nematic.EndpointCCheck184

/-!
# A coupling-dependent inequality with certified coefficients
-/

@[expose] public section
noncomputable section

namespace Nematic.EndpointC

open Batch Radix

set_option maxHeartbeats 0
set_option maxRecDepth 16384

theorem reconciled {ω : State} {v : ℕ → ℝ} (h : Local ω) (hv : Reads ω 7 v) :
    ∀ i<192, Limits v 256 128 9223372036854775808 (couple 256 gross (couple 256 little charge)) finalBill i := by
  apply stitch (fun i => Limits v 256 128 9223372036854775808 (couple 256 gross (couple 256 little charge)) finalBill i)
  exact ⟨Audit.tolerance h hv vat0,
    Audit.tolerance h hv vat1,
    Audit.tolerance h hv vat2,
    Audit.tolerance h hv vat3,
    Audit.tolerance h hv vat4,
    Audit.tolerance h hv vat5,
    Audit.tolerance h hv vat6,
    Audit.tolerance h hv vat7,
    Audit.tolerance h hv vat8,
    Audit.tolerance h hv vat9,
    Audit.tolerance h hv vat10,
    Audit.tolerance h hv vat11,
    Audit.tolerance h hv vat12,
    Audit.tolerance h hv vat13,
    Audit.tolerance h hv vat14,
    Audit.tolerance h hv vat15,
    Audit.tolerance h hv vat16,
    Audit.tolerance h hv vat17,
    Audit.tolerance h hv vat18,
    Audit.tolerance h hv vat19,
    Audit.tolerance h hv vat20,
    Audit.tolerance h hv vat21,
    Audit.tolerance h hv vat22,
    Audit.tolerance h hv vat23,
    Audit.tolerance h hv vat24,
    Audit.tolerance h hv vat25,
    Audit.tolerance h hv vat26,
    Audit.tolerance h hv vat27,
    Audit.tolerance h hv vat28,
    Audit.tolerance h hv vat29,
    Audit.tolerance h hv vat30,
    Audit.tolerance h hv vat31,
    Audit.tolerance h hv vat32,
    Audit.tolerance h hv vat33,
    Audit.tolerance h hv vat34,
    Audit.tolerance h hv vat35,
    Audit.tolerance h hv vat36,
    Audit.tolerance h hv vat37,
    Audit.tolerance h hv vat38,
    Audit.tolerance h hv vat39,
    Audit.tolerance h hv vat40,
    Audit.tolerance h hv vat41,
    Audit.tolerance h hv vat42,
    Audit.tolerance h hv vat43,
    Audit.tolerance h hv vat44,
    Audit.tolerance h hv vat45,
    Audit.tolerance h hv vat46,
    Audit.tolerance h hv vat47,
    Audit.tolerance h hv vat48,
    Audit.tolerance h hv vat49,
    Audit.tolerance h hv vat50,
    Audit.tolerance h hv vat51,
    Audit.tolerance h hv vat52,
    Audit.tolerance h hv vat53,
    Audit.tolerance h hv vat54,
    Audit.tolerance h hv vat55,
    Audit.tolerance h hv vat56,
    Audit.tolerance h hv vat57,
    Audit.tolerance h hv vat58,
    Audit.tolerance h hv vat59,
    Audit.tolerance h hv vat60,
    Audit.tolerance h hv vat61,
    Audit.tolerance h hv vat62,
    Audit.tolerance h hv vat63,
    Audit.tolerance h hv vat64,
    Audit.tolerance h hv vat65,
    Audit.tolerance h hv vat66,
    Audit.tolerance h hv vat67,
    Audit.tolerance h hv vat68,
    Audit.tolerance h hv vat69,
    Audit.tolerance h hv vat70,
    Audit.tolerance h hv vat71,
    Audit.tolerance h hv vat72,
    Audit.tolerance h hv vat73,
    Audit.tolerance h hv vat74,
    Audit.tolerance h hv vat75,
    Audit.tolerance h hv vat76,
    Audit.tolerance h hv vat77,
    Audit.tolerance h hv vat78,
    Audit.tolerance h hv vat79,
    Audit.tolerance h hv vat80,
    Audit.tolerance h hv vat81,
    Audit.tolerance h hv vat82,
    Audit.tolerance h hv vat83,
    Audit.tolerance h hv vat84,
    Audit.tolerance h hv vat85,
    Audit.tolerance h hv vat86,
    Audit.tolerance h hv vat87,
    Audit.tolerance h hv vat88,
    Audit.tolerance h hv vat89,
    Audit.tolerance h hv vat90,
    Audit.tolerance h hv vat91,
    Audit.tolerance h hv vat92,
    Audit.tolerance h hv vat93,
    Audit.tolerance h hv vat94,
    Audit.tolerance h hv vat95,
    Audit.tolerance h hv vat96,
    Audit.tolerance h hv vat97,
    Audit.tolerance h hv vat98,
    Audit.tolerance h hv vat99,
    Audit.tolerance h hv vat100,
    Audit.tolerance h hv vat101,
    Audit.tolerance h hv vat102,
    Audit.tolerance h hv vat103,
    Audit.tolerance h hv vat104,
    Audit.tolerance h hv vat105,
    Audit.tolerance h hv vat106,
    Audit.tolerance h hv vat107,
    Audit.tolerance h hv vat108,
    Audit.tolerance h hv vat109,
    Audit.tolerance h hv vat110,
    Audit.tolerance h hv vat111,
    Audit.tolerance h hv vat112,
    Audit.tolerance h hv vat113,
    Audit.tolerance h hv vat114,
    Audit.tolerance h hv vat115,
    Audit.tolerance h hv vat116,
    Audit.tolerance h hv vat117,
    Audit.tolerance h hv vat118,
    Audit.tolerance h hv vat119,
    Audit.tolerance h hv vat120,
    Audit.tolerance h hv vat121,
    Audit.tolerance h hv vat122,
    Audit.tolerance h hv vat123,
    Audit.tolerance h hv vat124,
    Audit.tolerance h hv vat125,
    Audit.tolerance h hv vat126,
    Audit.tolerance h hv vat127,
    Audit.tolerance h hv vat128,
    Audit.tolerance h hv vat129,
    Audit.tolerance h hv vat130,
    Audit.tolerance h hv vat131,
    Audit.tolerance h hv vat132,
    Audit.tolerance h hv vat133,
    Audit.tolerance h hv vat134,
    Audit.tolerance h hv vat135,
    Audit.tolerance h hv vat136,
    Audit.tolerance h hv vat137,
    Audit.tolerance h hv vat138,
    Audit.tolerance h hv vat139,
    Audit.tolerance h hv vat140,
    Audit.tolerance h hv vat141,
    Audit.tolerance h hv vat142,
    Audit.tolerance h hv vat143,
    Audit.tolerance h hv vat144,
    Audit.tolerance h hv vat145,
    Audit.tolerance h hv vat146,
    Audit.tolerance h hv vat147,
    Audit.tolerance h hv vat148,
    Audit.tolerance h hv vat149,
    Audit.tolerance h hv vat150,
    Audit.tolerance h hv vat151,
    Audit.tolerance h hv vat152,
    Audit.tolerance h hv vat153,
    Audit.tolerance h hv vat154,
    Audit.tolerance h hv vat155,
    Audit.tolerance h hv vat156,
    Audit.tolerance h hv vat157,
    Audit.tolerance h hv vat158,
    Audit.tolerance h hv vat159,
    Audit.tolerance h hv vat160,
    Audit.tolerance h hv vat161,
    Audit.tolerance h hv vat162,
    Audit.tolerance h hv vat163,
    Audit.tolerance h hv vat164,
    Audit.tolerance h hv vat165,
    Audit.tolerance h hv vat166,
    Audit.tolerance h hv vat167,
    Audit.tolerance h hv vat168,
    Audit.tolerance h hv vat169,
    Audit.tolerance h hv vat170,
    Audit.tolerance h hv vat171,
    Audit.tolerance h hv vat172,
    Audit.tolerance h hv vat173,
    Audit.tolerance h hv vat174,
    Audit.tolerance h hv vat175,
    Audit.tolerance h hv vat176,
    Audit.tolerance h hv vat177,
    Audit.tolerance h hv vat178,
    Audit.tolerance h hv vat179,
    Audit.tolerance h hv vat180,
    Audit.tolerance h hv vat181,
    Audit.tolerance h hv vat182,
    Audit.tolerance h hv vat183,
    Audit.tolerance h hv vat184,
    Audit.tolerance h hv vat185,
    Audit.tolerance h hv vat186,
    Audit.tolerance h hv vat187,
    Audit.tolerance h hv vat188,
    Audit.tolerance h hv vat189,
    Audit.tolerance h hv vat190,
    Audit.tolerance h hv vat191,trivial⟩
theorem lower {J : ℝ} {ω : State} (h : Minimizes J 1 ω)
    (ht : 0 ≤ 1+2*J) (hu : 0 ≤ -J)
    (hs : PointGroup.Symmetric ω) :
    8 * (Spectral.Enclosure.scale:ℝ) * (((0:ℤ):ℝ) - ↑(4:ℤ)*(1+2*J)) * drift ω ≤
      claim.bound correction (1+2*J) (cBond ω false) (dBond ω false)
      (bragg ω/20) (Diagram.straight.drift ω) (Diagram.bent.drift ω) := by
  let v := fun k => Diagram.expect ω (decode 7 k)
  have hv : Reads ω 7 v := fun _ _ => rfl
  rw [mul_assoc (8 * _)]
  apply Beam.settle₇ (n:=192) (budget:=9223372036854775808) (x:=gross) (c:=couple 256 little charge) (y:=finalBill)
    h ht hu hs hv spectrum valid rfl fits target
    (profit h.1 hs hv) _ (reconciled h.1.1 hv)
  rw [couple_cost]
  exact le_add_of_nonneg_of_le (tails h ht hu hs hv) (account h ht hu hs hv).symm.le

end Nematic.EndpointC
