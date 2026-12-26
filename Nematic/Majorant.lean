module

public import Nematic.SwapSign
public import Nematic.CrossNorm
public import Nematic.ReflectedAxis

/-!
# Domination by three quadrupolar channels in a common frame
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Velocity

open NormedSpace
open scoped Matrix.Norms.L2Operator

open Response Patch Matrix

variable {D F G : Domain} {J : ℝ} {ω : State} {A : Mat} {n L k r : ℕ} {T : ℝ}

open OrderMean RP

def tripleSum (ω : State) (x y : Cell) :=
  cov ω (cross 0 1) x y + cov ω (cross 0 2) x y + cov ω (cross 1 2) x y

theorem D_shift (h : TI ω) (x y : Cell) : RP.D ω (y-x) = 6*dCorr ω x y := by
  have he (i j : Ind) : ω [(x,i),(y,j)] = ω [(0,i),(y-x,j)] := by
    simpa using h.2 x [(0,i),(y-x,j)]
  simp only [RP.D,dCorr,transMean,repaintMean,he]

variable {x y : Cell} {R : RMat}

theorem majorant (hm : Minimizes J 1 ω) (hj : Interior J 1)
    (hr : Frame R) (hxy : x ≠ y) :
    |RP.D ω (y-x)| ≤ tripleSum (turn R ω) x y := by
  rw [D_shift hm.1,← d_turn hm.1.1 hr]
  have h (a b : C) := hm.sign hj (selected_self hm.1.1) hr (route_pair hxy a b)
  have s (a b : C) := hm.sign hj (selected_self hm.1.1) hr (route_swap hxy a b)
  rw [abs_le]
  simp only [tripleSum,cov,two_cross,Complex.add_re,dCorr,repaintMean,transMean,Fin.sum_univ_three]
  constructor
  · linarith only [h 0 1,h 1 0,h 0 2,h 2 0,h 1 2,h 2 1]
  · linarith only [s 0 1,s 1 0,s 0 2,s 2 0,s 1 2,s 2 1]

end Nematic.Velocity
