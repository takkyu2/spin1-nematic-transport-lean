module

public import Nematic.MirrorSpread

/-!
# Two copies on each side of a reflection plane
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.RP

open Matrix
open scoped ComplexOrder MatrixOrder


open Mirror
abbrev Twice (I : Type) := I ⊕ I

variable {I : Type} [Fintype I]

def diag2 (A B : M I) := fromBlocks A 0 0 B
def twin (A : M I) := diag2 A A
def sign (I : Type) := diag2 (1 : M I) (-1)
def hat (X : M I) := fromBlocks (left X) X Xᴴ (right X)

theorem twin_mul (A B : M I) : twin (A*B) = twin A * twin B := by
  simp [twin,diag2,fromBlocks_multiply]
section
omit [Fintype I]

theorem twin_add (A B : M I) : twin (A+B) = twin A + twin B := by
  simp [twin,diag2,fromBlocks_add]
theorem twin_smul (t : ℝ) (A : M I) : twin (t • A) = t • twin A := by
  ext i j : 1; cases i <;> cases j <;> simp [twin,diag2]
theorem twin_adj (A : M I) : (twin A)ᴴ = twin Aᴴ := by simp [twin,diag2,fromBlocks_conjTranspose]
theorem twin_one : twin (1 : M I) = 1 := by simp [twin,diag2,fromBlocks_one]
theorem twin_zero : twin (0 : M I) = 0 := by simp [twin,diag2]
theorem twin_neg (A : M I) : twin (-A) = -twin A := by simp [twin,diag2,fromBlocks_neg]

theorem twin_sum {α : Type} (s : Finset α) (f : α → M I) :
    twin (∑ i ∈ s, f i) = ∑ i ∈ s, twin (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [twin_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,twin_add,ih]

theorem sign_adj (I : Type) : (sign I)ᴴ = sign I := by simp [sign,diag2,fromBlocks_conjTranspose]
end
theorem sign_sq (I : Type) [Fintype I] : sign I * sign I = 1 := by
  simp [sign,diag2,fromBlocks_multiply,fromBlocks_one]
theorem sign_comm (A : M I) : Commute (sign I) (twin A) := by
  simp [Commute,SemiconjBy,sign,twin,diag2,fromBlocks_multiply]

theorem hat_mass (X : M I) : hs (hat X) (hat X) = 4 * hs X X := by
  simp only [hat,hs,fromBlocks_conjTranspose,fromBlocks_multiply,conjTranspose_conjTranspose,
    left_adj,right_adj,left_sq,right_sq,trace_blocks,trace_add,Complex.add_re]
  rw [trace_mul_comm Xᴴ]
  ring

theorem sign_null (X : M I) : gram (hat X) (sign I) (sign I) = 0 := by
  simp [hat,gram,hs,sandwich,sign,diag2,fromBlocks_conjTranspose,fromBlocks_multiply,trace_blocks]

theorem sign_test (X A B : M I) :
    gram (hat X) (twin B * sign I) (diag2 A 0) = cross (left X) A B - cross X A B := by
  have hh : cross (left X) B A = cross (left X) A B := by
    simpa only [left_adj] using cross_symm (left X) A B
  rw [← hh,← cross_symm X]
  simp [hat,gram,cross,hs,sandwich,sign,twin,diag2,fromBlocks_conjTranspose,
    fromBlocks_multiply,trace_blocks,sub_eq_add_neg]

theorem hat_positive (X : M I) : (hat X).PosSemidef := completion X

theorem hs_projection {A : M I} (h : Aᴴ * A = A) (Y : M I) : hs (A*Y) (A*Y) ≤ hs Y Y := by
  have he : hs (A*Y) (A*Y) = hs Y (A*Y) := by
    rw [hs_left,← Matrix.mul_assoc,h]
  have hp := hs_pos.nn (Y - A*Y)
  rw [hs_pos.diff,← he] at hp
  linarith

end Nematic.RP
