module

public import Nematic.ReflectedSpin
public import Nematic.Gradient

/-!
# The complex physical spin dot product and its local bound
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Velocity

open NormedSpace
open scoped Matrix.Norms.L2Operator

open Response Patch Matrix

variable {X : Type} [Fintype X] {x y : X} {ω : State}

theorem spin_square (hx : x ≠ y) : ‖dotSpin x y‖^2 ≤ 4 := by
  have he := CStarRing.norm_star_mul_self (x:=dotSpin x y)
  rw [Matrix.star_eq_conjTranspose,dot_hermitian hx,← sq,dot_sq hx] at he
  rw [sq,← he]
  apply (norm_add_le ..).trans
  rw [norm_one]
  linarith only [pair_norm hx]

theorem real_spin {m : Table X} (h : Rep m) (hx : x ≠ y) :
    moment m (dotSpin x y) = ((transMean m x y - repaintMean m x y : ℝ):ℂ) := by
  have he := h.adj (dotSpin x y)
  rw [dot_hermitian hx] at he
  apply Complex.ext
  · simp only [dot_eq,swapOp,pairOp,moment_sub,moment_sum,moment_units h,Complex.sub_re,
      Complex.re_sum,Complex.ofReal_re,transMean,repaintMean]
  have hi := congrArg Complex.im he
  rw [Complex.conj_im] at hi
  rw [Complex.ofReal_im]
  linarith

theorem spin_two {m : Table X} (h : Rep m) (hn : m [] = 1) (hx : x ≠ y) :
    |transMean m x y - repaintMean m x y| ≤ 2 := by
  let A := dotSpin x y
  have he := (state_bound h hn A).trans (spin_square hx)
  have ht : Aᴴ = A := dot_hermitian hx
  have hh (t : ℝ) := h.square (A + (t:ℂ) • 1)
  simp only [ht,conjTranspose_add,conjTranspose_smul,conjTranspose_one,Complex.star_def,
    Complex.conj_ofReal,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,
    moment_add,moment_smul,moment_one h,hn,Complex.add_re,Complex.mul_re,
    Complex.ofReal_im,Complex.ofReal_re,zero_mul,sub_zero,mul_zero] at hh
  have hp : (moment m A).re = transMean m x y - repaintMean m x y := by
    rw [show A = dotSpin x y from rfl,real_spin h hx,Complex.ofReal_re]
  rw [ht] at he
  rw [abs_le]
  constructor <;> linarith only [he,hp,hh 2,hh (-2)]

theorem spin_equals (h : Local ω) {z : Cell} (hz : z ≠ 0) :
    spinCorr ω z = ((-RP.D ω z : ℝ):ℂ) ∧ |RP.D ω z| ≤ 2 := by
  let F : Domain := {0,z}
  let i : F := ⟨0,by simp [F]⟩
  let j : F := ⟨z,by simp [F]⟩
  have he : i ≠ j := fun e => hz (congrArg Subtype.val e.symm)
  let m := pull (inPatch F) ω
  have hr : Rep m := h.rep _
  have hv : RP.D ω z = -(transMean m i j - repaintMean m i j) := by
    rw [RP.D,dCorr]
    change 6*((repaintMean ω 0 z-transMean ω 0 z)/6) =
      -(transMean ω 0 z-repaintMean ω 0 z)
    ring
  rw [hv,neg_neg,abs_neg]
  refine ⟨?_,spin_two hr h.unit he⟩
  rw [← real_spin hr he,dotSpin,moment_sum]
  simp only [put_pair m hr]
  rfl

end Nematic.Velocity
