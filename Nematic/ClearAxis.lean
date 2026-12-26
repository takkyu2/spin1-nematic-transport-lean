module

public import Nematic.SpinFrame
public import Nematic.Rectangles

/-!
# Vanishing square means in the off-diagonal channels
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

open OrderMean

def cross (a b : C) : Mat := single a b 1 + single b a 1

theorem mean_square (h : TI ω) (A : Mat) (L : ℕ) :
    variance ω A (rect (L+3) (L+3)) = sample L (cov ω A 0) := by
  have he (x y : Cell) : cov ω A x y = cov ω A 0 (y-x) := by
    simpa using cov_shift h A 0 (y-x) x
  rw [rect_square,square_map,variance,Finset.card_map,Finset.card_univ,sq]
  simp only [Finset.sum_map,sample,block_formula,← Finset.sum_div,div_div,volume]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => he _ _

theorem two_cross (ω : State) (x y : Cell) (a b : C) :
    two ω x y (cross a b) (cross a b) =
      ω [(x,a,b),(y,a,b)] + ω [(x,a,b),(y,b,a)] +
      (ω [(x,b,a),(y,a,b)] + ω [(x,b,a),(y,b,a)]) := by
  simp [two,cross,Fintype.sum_prod_type,single_apply,ite_and,add_mul,mul_add,
    ite_mul,mul_ite,Finset.sum_add_distrib]
  ring

theorem cross_clear {R : RMat} (hr : Frame R)
    (h0 : ∀ a b, a ≠ b → turn R ω [(0,a,b)] = 0)
    (hw : ω ∈ (face J 1).extremePoints ℝ) {a b : C} (hab : a ≠ b) :
    Clear (turn R ω) (cross a b) := by
  apply (tendsto_add_atTop_iff_nat 3).mp
  simp only [mean_square (min_turn hw.1 hr).1]
  refine (tendsto_iff_ultrafilter _ _ _).mpr ?_
  intro U hu
  have hp (i j : C) (hij : i ≠ j) (k l : C) :
      HasAvg U (fun z => turn R ω [(0,i,j),(z,k,l)]) 0 := by
    simpa only [h0 i j hij,zero_mul] using rotated_pair hu hw R (i,j) (k,l)
  have he := (((hp a b hab a b).add (hp a b hab b a)).add
    ((hp b a hab.symm a b).add (hp b a hab.symm b a))).re
  change Tendsto (fun n => sample n (fun x => cov (turn R ω) (cross a b) 0 x)) _ _
  simpa only [cov,two_cross,zero_add,Complex.zero_re] using he

end Nematic.Velocity
