module

public import Nematic.Signal
public import Nematic.Continuity

/-!
# Operator bounds on the spin-one bonds
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Velocity

open NormedSpace
open scoped Matrix.Norms.L2Operator

open Response Patch Matrix


variable {X : Type} [Fintype X] {x y : X}

theorem product_x (hx : x ≠ y) (a b c d : C) (A : Op X) :
    unitOp x (a,b) * unitOp y (c,d) * A = unitOp y (c,d) * (unitOp x (a,b) * A) := by
  rw [unitOp_commute hx,mul_assoc]

theorem swap_sq (hx : x ≠ y) : swapOp x y * swapOp x y = 1 := by
  have he (a b : C) : unitOp x (a,b) * unitOp y (b,a) * swapOp x y =
      unitOp x (a,a) * unitOp y (b,b) := by
    conv_lhs => arg 2; rw [swapOp]
    simp only [Finset.mul_sum,← Matrix.mul_assoc]
    simp only [Matrix.mul_assoc (unitOp x (a,b)) (unitOp y (b,a)),
      unitOp_commute hx.symm (b,a),← Matrix.mul_assoc,
      units_mul,ite_mul,Matrix.zero_mul]
    simp
    simp [Matrix.mul_assoc,units_mul]
  conv_lhs => arg 1; rw [swapOp]
  simp only [Finset.sum_mul,he,← Finset.mul_sum,units_sum,mul_one]

theorem pair_sq (hx : x ≠ y) : pairOp x y * pairOp x y = (3:ℂ) • pairOp x y := by
  have he (a b : C) : unitOp x (a,b) * unitOp y (a,b) * pairOp x y =
      unitOp y (a,a) * pairOp x y := by
    rw [product_x hx,move_pair hx,← Matrix.mul_assoc,units_mul,ite_eq_left rfl]
  conv_lhs => arg 1; rw [pairOp]
  simp only [Finset.sum_mul,he,Finset.sum_const,Finset.card_univ,show Fintype.card C = 3 from rfl,
    ← Finset.smul_sum]
  rw [← Finset.sum_mul,units_sum,one_mul]
  rw [show (3:ℂ) = ((3:ℕ):ℂ) by norm_num,Nat.cast_smul_eq_nsmul]

theorem swap_norm (hx : x ≠ y) : ‖swapOp x y‖ = 1 := by
  have he := dot_hermitian hx
  rw [dot_eq,conjTranspose_sub,pair_adj _ _ hx] at he
  have hs := sub_left_inj.mp he
  have hh := CStarRing.norm_star_mul_self (x:=swapOp x y)
  rw [Matrix.star_eq_conjTranspose,hs,swap_sq hx,norm_one] at hh
  nlinarith [norm_nonneg (swapOp x y)]

theorem pair_norm (hx : x ≠ y) : ‖pairOp x y‖ ≤ 3 := by
  have hh := CStarRing.norm_star_mul_self (x:=pairOp x y)
  rw [Matrix.star_eq_conjTranspose,pair_adj _ _ hx,pair_sq hx,norm_smul] at hh
  norm_num at hh
  rcases hh with h|h
  · exact h.ge
  simp [h]

theorem unit_norm (x : X) (i : Ind) : ‖unitOp x i‖ ≤ 1 := by
  obtain ⟨a,b⟩ := i
  have h (a : C) := CStarRing.norm_star_mul_self (x:=unitOp x (a,b))
  simp only [Matrix.star_eq_conjTranspose,unitOp_adj,Prod.swap_prod_mk,units_mul,ite_true] at h
  nlinarith only [h a,h b,sq_nonneg (‖unitOp x (b,b)‖-1)]

theorem local_norm (D : Domain) (z : Cell) (A : Mat) : ‖localOp D z A‖ ≤ scale A := by
  apply (norm_sum_le ..).trans
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_smul]
  apply mul_le_of_le_one_right (norm_nonneg _)
  unfold site
  split
  · exact unit_norm _ _
  simp

theorem bond_norm {J : ℝ} (ht : 0 ≤ 1+2*J) (hu : 0 ≤ -J)
    {D : Domain} {e : Link} (he : e ∈ links D) :
    ‖piece D J e‖ ≤ 3 := by
  let b : links D := ⟨e,he⟩
  have hh := axial D b
  rw [piece_eq J b]
  apply (norm_sub_le ..).trans
  rw [norm_smul,norm_smul,swap_norm hh,← Complex.ofReal_one,← Complex.ofReal_add,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonpos (by linarith : J ≤ 0),abs_of_nonneg (by linarith : 0 ≤ 1+J)]
  nlinarith only [pair_norm hh,hu,ht]

end Nematic.Velocity
