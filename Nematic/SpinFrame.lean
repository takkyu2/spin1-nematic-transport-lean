module

public import Nematic.ExtremeFace
public import Nematic.IsotropicDrude

/-!
# Choice of spin frame before passing to the limit
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.OrderMean


variable {U : Ultrafilter ℕ} {ω : State} {J K : ℝ} {R : RMat}

theorem min_turn (hm : Minimizes J K ω) (hr : Frame R) : Minimizes J K (turn R ω) := by
  refine ⟨⟨hm.1.1.turns hr,?_⟩,?_⟩
  · intro x w
    rw [turn_map,show (fun u => ω (relabel (x+·) u)) = ω from funext (hm.1.2 x)]
  intro η hη
  simpa only [densityEnergy,turn_gain hr] using hm.2 η hη

theorem d_turn (hl : Local ω) (hr : Frame R) (x y : Cell) :
    dCorr (turn R ω) x y = dCorr ω x y := by
  have he := turn_gain hr 1 0 ω x y
  rw [gain_corr (hl.turns hr),gain_corr hl] at he
  linarith

theorem rotated_pair (hu : Expands U) (hw : ω ∈ (face J K).extremePoints ℝ)
    (R : RMat) (i j : Ind) :
    HasAvg U (fun z => turn R ω [(0,i),(z,j)]) (turn R ω [(0,i)] * turn R ω [(0,j)]) := by
  simp only [turn,Finset.sum_mul]
  refine sum fun a => ?_
  rw [mul_assoc,Finset.mul_sum]
  refine HasAvg.mul (sum fun b => ?_) _
  rw [mul_left_comm]
  exact (point_pair hu hw a b).mul _

theorem rotate_one (hr : Frame R) {z : Axes} (he : ∀ i, ω [(0,i)] = axis z.val.1 z.val.2 i)
    (i : Ind) : turn R ω [(0,i)] = (mon (moveAxis hr z) [i]:ℂ) := by
  rw [move_entry hr,Complex.ofReal_sum]
  simp only [turn,he]
  apply Finset.sum_congr rfl
  rintro ⟨a,b⟩ _
  simp only [Complex.ofReal_mul,entry,mon_one]
  simp [axis]

theorem diagonal (hj : Interior J K) (hw : ω ∈ (face J K).extremePoints ℝ) :
    ∃ R, Frame R ∧ ∀ a b, a ≠ b → turn R ω [(0,a,b)] = 0 := by
  obtain ⟨z,he⟩ := point_axis hj hw
  obtain ⟨R,hr,h0⟩ := Response.frame_row z.property.2 0
  have hh (a : C) : moved R z.val.2 a = if a = 0 then 1 else 0 := by
    simpa only [moved,Matrix.transpose_apply,h0] using hr.inv.contract a 0
  refine ⟨R,hr,fun a b hab => ?_⟩
  rw [rotate_one hr he,mon_one]
  by_cases ha : a=0
  · subst a
    simp [moveAxis,hh,hab,Ne.symm hab]
  simp [moveAxis,hh,ha,hab]

end Nematic.OrderMean
