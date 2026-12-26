module

public import Nematic.Gaussian

/-!
# Multiplicative site weights in the zero-temperature reflection comparison
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.RP

open Matrix
open scoped ComplexOrder MatrixOrder


open Mirror

variable {I X : Type} [Fintype I] [Fintype X] {t u : ℝ}

theorem scaled (Z A : Matrix I I ℂ) (a b : ℝ) :
    2 * a*b * cross Z A A ≤ a^2 * cross (left Z) A A + b^2 * cross (right Z) A A := by
  have he (U : Matrix I I ℂ) (s t : ℝ) :
      cross U (s • A) (t • A) = s*t * cross U A A := by
    simp [cross,mul_assoc]
    ring
  have hh := reflection Z (a • A) (b • A)
  rw [he,he,he] at hh
  linarith

theorem sqPair_eq (d : Cut X I) (ψ : Wave X) (i : I) (r : Ind) :
    let A := unitOp i r + unitOp i r.swap
    sqPair ψ (d.l i) (d.r i) r = cross (d.pack ψ) A A := by
  have e (Z A B D : Op I) :
      cross Z (A+B) D = cross Z A D + cross Z B D := by simp [cross,Matrix.add_mul]
  have f (Z A B D : Op I) :
      cross Z A (B+D) = cross Z A B + cross Z A D := by simp [cross,Matrix.mul_add,Matrix.add_mul]
  simp only [sqPair,d.both,e,f]
  ring

theorem weighted (d : Cut X I) (ht : 0 ≤ t) (hu : 0 ≤ u) (ψ : Wave X) (i : I) (a b : ℝ) :
    a^2 * bare t u (d.first ψ) (d.l i) (d.r i) +
    b^2 * bare t u (d.second ψ) (d.l i) (d.r i) ≤
    2*a*b * bare t u ψ (d.l i) (d.r i) := by
  let D := d.pack ψ
  have he (A : Ind → Op I) := Finset.sum_le_sum (s:=Finset.univ) fun r _ => scaled D (A r) a b
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at he
  simp only [bare,d.both,sqPair_eq,Cut.pack_first,Cut.pack_second]
  have h1 := mul_le_mul_of_nonneg_left (he (unitOp i)) ht
  have h2 := mul_le_mul_of_nonneg_left (he (fun r => unitOp i r + unitOp i r.swap)) hu
  unfold D at h1 h2
  linarith only [h1,h2]

def charge (t u p δ : ℝ) (ψ : Wave X) (f : X → ℝ) (x y : X) :=
  f x * f y * bare t u ψ x y + p/4 * (f x^2+f y^2) + δ * (f x-f y)^2

theorem charge_comm (t u p δ : ℝ) (ψ : Wave X) (f : X → ℝ) (x y : X) :
    charge t u p δ ψ f x y = charge t u p δ ψ f y x := by
  rw [charge,charge,bare_comm t u ψ x y]
  ring

end Nematic.RP
