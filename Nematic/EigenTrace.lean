module

public import Nematic.LoopTransfer
public import Nematic.Ground

/-!
# Spectral trace formulas with no simplicity hypothesis on eigenvalues
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Loops

open Matrix


variable {X : Type} [Fintype X] {H : Op X}

def vec (h : H.IsHermitian) (i : Config X) : Wave X :=
  (h.eigenvectorBasis i).ofLp
def level (h : H.IsHermitian) (i : Config X) : ℝ := h.eigenvalues i

theorem vec_unit (h : H.IsHermitian) (i : Config X) : mass (vec h i) = 1 := by
  unfold mass vec
  rw [← EuclideanSpace.norm_sq_eq,h.eigenvectorBasis.norm_eq_one,one_pow]

theorem action (h : H.IsHermitian) (i : Config X) :
    H *ᵥ vec h i = (level h i : ℂ) • vec h i := by
  rw [vec,level,h.mulVec_eigenvectorBasis]
  ext z : 1
  simp [Complex.real_smul]

theorem ev_action (h : H.IsHermitian) (i : Config X) :
    ev (vec h i) H = (level h i : ℂ) := by
  have he := ev_one (vec h i)
  rw [vec_unit] at he
  simp only [ev,one_mulVec,Complex.ofReal_one] at he
  rw [ev,action]
  simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm (conj _),← Finset.mul_sum,he,mul_one]

theorem resolution (h : H.IsHermitian) (A : Op X) :
    A.trace = ∑ i, ev (vec h i) A := by
  let U : Op X := h.eigenvectorUnitary
  have hh : U * Uᴴ = 1 := h.eigenvectorUnitary.property.2
  have hv (z i) : U z i = vec h i z := h.eigenvectorUnitary_apply _ _
  calc
    _ = (Uᴴ * (A*U)).trace := by rw [trace_mul_comm,Matrix.mul_assoc,hh,mul_one]
    _ = _ := by
      rw [trace]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [diag_apply,Matrix.mul_apply,conjTranspose_apply,hv,ev,mulVec,dotProduct,
        Complex.star_def]

theorem rank_trace (H : Op X) (ψ : Wave X) :
    (vecMulVec ψ (star ψ) * H).trace = ev ψ H := by
  simp only [trace,diag_apply,Matrix.mul_apply,vecMulVec_apply,Pi.star_apply,Complex.star_def,
    ev,mulVec,dotProduct,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem rank_pos (v ψ : Wave X) : 0 ≤ (ev v (vecMulVec ψ (star ψ))).re := by
  have hh : ev v (vecMulVec ψ (star ψ)) =
      conj (∑ i, conj (ψ i)*v i) * (∑ i, conj (ψ i)*v i) := by
    simp only [ev,mulVec,dotProduct,vecMulVec_apply,Pi.star_apply,Complex.star_def,map_sum,
      map_mul,starRingEnd_self_apply,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hh,Complex.conj_mul',← Complex.ofReal_pow,Complex.ofReal_re]
  positivity

theorem trace_diag (h : H.IsHermitian) (A B : Op X) (f : Config X → ℂ)
    (hb : ∀ i, B *ᵥ vec h i = f i • vec h i) :
    (A * B).trace = ∑ i, f i * ev (vec h i) A := by
  rw [resolution h]
  exact Finset.sum_congr rfl fun i _ => by
    rw [ev,← Matrix.mulVec_mulVec,hb,Matrix.mulVec_smul,ev,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by simp [mul_left_comm]

theorem rayleigh (h : H.IsHermitian) (m : ℝ) (hh : ∀ i, level h i ≤ m) (ψ : Wave X) :
    (ev ψ H).re ≤ m * mass ψ := by
  have hn := congrArg Complex.re (resolution h (vecMulVec ψ (star ψ)))
  have he : (vecMulVec ψ (star ψ)).trace = (mass ψ:ℂ) := by
    simpa only [mul_one,ev_one] using rank_trace (1:Op X) ψ
  rw [he,Complex.ofReal_re,Complex.re_sum] at hn
  rw [← rank_trace,trace_diag h _ H (fun i => (level h i : ℂ)) (action h),hn,
    Complex.re_sum,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    rw [Complex.re_ofReal_mul]
    exact mul_le_mul_of_nonneg_right (hh i) (rank_pos _ _)

end Nematic.Loops
