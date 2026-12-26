module

public import Nematic.SpinAxis
public import Nematic.WardBound

/-!
# Optimising the matrix source before returning to the mixture
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Response

open Matrix
open scoped InnerProductSpace


open OrderMean MeasureTheory

def optimal (a : C → ℝ) (z : Axes) : Mat := of fun i j => ↑(value (rateUnit a (i,j)) z)

theorem optimal_real (a : C → ℝ) (z : Axes) (i j : C) : (optimal a z i j).im = 0 := by
  simp [optimal]

theorem optimal_adj (a : C → ℝ) (z : Axes) : (optimal a z)ᴴ = optimal a z := by
  ext i j
  simp only [conjTranspose_apply,optimal,of_apply,Complex.star_def,Complex.conj_ofReal,rate_value,responseAxis]
  congr 1
  ring

theorem turn_expand (a : C → ℝ) (A : Mat) :
    turnRate (generator a) A = ∑ i : Ind, A i.1 i.2 • rateUnit a i := by
  have h : A = ∑ i : Ind, A i.1 i.2 • single i.1 i.2 (1:ℂ) := by
    ext i j
    simp [Fintype.sum_prod_type,Matrix.single_apply,ite_and]
  conv_lhs => rw [h]
  simp only [rateUnit,turnRate,Finset.mul_sum,Finset.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
    ← Finset.sum_sub_distrib,← smul_sub,Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

theorem optimum_gain {η : State} (z : Axes) (h : ∀ i, η [(0,i)] = axis z.val.1 z.val.2 i)
    (a : C → ℝ) :
    lower η (generator a) (optimal a z) = gainAxis a z := by
  have hc (i : Ind) : (oneSite η (rateUnit a i)).re = value (rateUnit a i) z := by
    simp only [oneSite,Complex.re_sum,h,Complex.mul_re,rate_real,zero_mul,sub_zero]
    simp [value,mon]
  have ht : torque η (generator a) (optimal a z) = gainAxis a z := by
    rw [torque,turn_expand,← axis_sq]
    simp only [oneSite,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [optimal,of_apply,Complex.re_ofReal_mul]
    change value (rateUnit a i) z * (oneSite η (rateUnit a i)).re = _
    rw [hc,sq]
  have hr : rSize (optimal a z) = gainAxis a z := by
    simp only [rSize,optimal,of_apply,Complex.ofReal_re,← axis_sq]
  rw [lower,ht,hr]
  ring

def directional (M : Joint Cell) (a : C → ℝ) := ∑ i : Ind, quadratic M (rateUnit a i)

theorem directional_law {M : Joint Cell} {μ : Measure Axes} (h : Law M μ) (a : C → ℝ) :
    directional M a = ∫ z, gainAxis a z ∂μ := by
  have := h.1
  have hi (i : Ind) : Integrable (fun z => value (rateUnit a i) z ^ 2) μ :=
    ((value_cont _).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp only [directional,law_quad h (rate_real _ _),← axis_sq,integral_finsetSum _ (fun i _ => hi i)]

theorem canonical_law {η : State} (h : Local η) (z : Axes) :
    Law (canonical η z.val.1 z.val.2) (Measure.dirac z) := by
  refine ⟨Measure.dirac.isProbabilityMeasure,fun l => ?_⟩
  rw [integral_dirac,canonical,h.unit,one_mul]; rfl

theorem canonical_ward {J : ℝ} {η : State} (ht : 0 ≤ 1+2*J) (hu : 0 ≤ -J)
    (hm : Minimizes J 1 η) (z : Axes) (h : ∀ i, η [(0,i)] = axis z.val.1 z.val.2 i)
    (a : C → ℝ) {e : Spatial} (he : UnitDir e) (s : Sections J η) {ν : ℝ} (hν : 0 < ν) :
    directional (canonical η z.val.1 z.val.2) a ≤ optical s a e ν := by
  rw [directional_law (canonical_law hm.1.1 z),integral_dirac,← optimum_gain z h a]
  exact optical_ward hm ht hu s a he (optimal_adj _ _) (optimal_real _ _) hν

end Nematic.Response
