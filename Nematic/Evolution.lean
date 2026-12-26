module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Tactic.NoncommRing

/-!
# Time evolution in a finite system and a differential comparison
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Velocity

open NormedSpace
open scoped Matrix.Norms.L2Operator


variable {V : Type} [CStarAlgebra V]

def ad (H A : V) := H*A-A*H
def U (H : V) (t : ℝ) := exp (t • (Complex.I • H))
def flow (H A : V) (t : ℝ) := U H t * A * U (-H) t

variable {H K A B : V}

theorem unitary_U (h : IsSelfAdjoint H) (t : ℝ) : U H t ∈ unitary V := by
  let rat : NormedAlgebra ℚ V := NormedAlgebra.restrictScalars ℚ ℂ V
  apply exp_mem_unitary_of_mem_skewAdjoint
  have hh := IsSelfAdjoint.smul_mem_skewAdjoint
    (show Complex.I ∈ skewAdjoint ℂ from Complex.conj_I) h
  rw [skewAdjoint.mem_iff,star_smul,star_trivial,skewAdjoint.mem_iff.mp hh,smul_neg]

theorem norm_flow (h : IsSelfAdjoint H) (A : V) (t : ℝ) : ‖flow H A t‖ = ‖A‖ := by
  rw [flow,CStarRing.norm_mul_mem_unitary _ (unitary_U h.neg t),
    CStarRing.norm_mem_unitary_mul _ (unitary_U h t)]

theorem flow_zero (H A : V) : flow H A 0 = A := by simp [flow,U]

theorem flow_comm (h : Commute H B) (ha : Commute A B) (t : ℝ) :
    Commute (flow H A t) B :=
  (((h.smul_left Complex.I).smul_left t).exp_left.mul_left ha).mul_left
    (((h.neg_left.smul_left Complex.I).smul_left t).exp_left)

theorem flow_adj (h : IsSelfAdjoint H) (ha : IsSelfAdjoint A) (t : ℝ) :
    IsSelfAdjoint (flow H A t) := by
  have he (K : V) (hk : IsSelfAdjoint K) : star (U K t) = U (-K) t := by
    simp [U,star_exp,star_smul,hk.star_eq,Complex.conj_I]
  simp only [IsSelfAdjoint,flow,star_mul,he H h,he _ h.neg,neg_neg,ha.star_eq,mul_assoc]

theorem flow_deriv (H A : V) (t : ℝ) :
    HasDerivAt (flow H A) (Complex.I • ad H (flow H A t)) t := by
  have h := ((hasDerivAt_exp_smul_const' (Complex.I • H) t).mul_const A).mul
    (hasDerivAt_exp_smul_const (Complex.I • -H) t)
  convert h using 1
  · rfl
  simp only [flow,U,ad,smul_add,smul_mul_assoc,mul_smul_comm,smul_neg,mul_neg,
    mul_assoc,sub_eq_add_neg]

theorem moving {F : ℝ → V} {F' : V} {t : ℝ} (hf : HasDerivAt F F' t) (K : V) :
    HasDerivAt (fun s => flow (-K) (F s) s) (flow (-K) (F' - Complex.I • ad K (F t)) t) t := by
  have h := ((hasDerivAt_exp_smul_const (Complex.I • -K) t).mul hf).mul
    (hasDerivAt_exp_smul_const' (Complex.I • - -K) t)
  convert h using 1
  · rfl
  simp only [flow,U,ad,smul_sub,smul_mul_assoc,mul_smul_comm,smul_neg,
    neg_mul,mul_neg,mul_assoc,mul_sub,sub_mul,add_mul,neg_neg,Pi.mul_apply]
  abel

theorem ad_diff (h : Commute A K) (H B : V) :
    ad A (ad H B) - ad K (ad A B) = ad A (ad (H-K) B) := by
  have he : A*K = K*A := h.eq
  unfold ad
  noncomm_ring [he,show A*(K*B)=K*(A*B) by rw [← mul_assoc,he,mul_assoc]]

theorem ad_bound (A B : V) : ‖ad A B‖ ≤ 2*‖A‖*‖B‖ := by
  exact (norm_sub_le ..).trans ((add_le_add (norm_mul_le A B) (norm_mul_le B A)).trans_eq (by ring))

end Nematic.Velocity
