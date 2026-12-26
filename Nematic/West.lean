module

public import Nematic.WireStar
public import Nematic.Intensity
public import Nematic.WeaveBound
public import Nematic.Transport

/-!
# Bounding the bond correlations on the interval
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Region

open Diagram


def goal (e : ℝ) := orderFloor (1-4*e) / 20

def trial (e : ℝ) := 7640213987/10000000000 + e*(1704874897/10000000000)

theorem box {e c d : ℝ} (he : 0 ≤ e) (ht : e ≤ 1/4)
    (hx : 5*c+3*d ≤ 7/6 ∧ 5*c-3*d ≤ 2/3)
    (hh : trial e ≤ 5*c+3*e*d) :
    0 ≤ c ∧ c ≤ 1/4 ∧ 0 ≤ d ∧ d ≤ 1/2 := by
  unfold trial at hh
  have hd : 0 ≤ d := by
    by_contra! hd
    linarith [hx.2,mul_nonpos_of_nonneg_of_nonpos he hd.le]
  have hc : 0 ≤ c := by
    linarith [hx.1,mul_le_mul_of_nonneg_right ht hd]
  exact ⟨hc,by linarith [hx.1],hd,by linarith [hx.1]⟩

end Nematic.Region
