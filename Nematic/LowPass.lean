module

public import Nematic.ModeSine
public import Nematic.SineFilter

/-!
# Replacing the equal-time correlations by their low energy parts
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Velocity

open NormedSpace
open scoped Matrix.Norms.L2Operator

open Response Patch Matrix


open intervalIntegral

variable {J : ℝ} {ω : State} {D : Domain} {A : Mat} {x y : Cell} {r : ℕ} {T : ℝ}

theorem finite_sine {ι : Type} [Fintype ι] (c E : ι → ℝ) (ht : 0 ≤ T) {b : ℝ}
    (h : ∀ t, 0 < t → t ≤ T → |∑ i, Real.sin (t*E i) * c i| ≤ b*t) :
    |∑ i, Si (T*E i) * c i| ≤ b*T := by
  let g (i : ι) (t : ℝ) := E i * Real.sinc (t*E i) * c i
  have he (i : ι) : Si (T*E i) * c i = ∫ t in (0:ℝ)..T, g i t := by
    unfold g
    rw [integral_mul_const,integral_const_mul]
    by_cases h : E i = 0
    · simp [h,Si_zero]
    rw [integral_comp_mul_right Real.sinc h,zero_mul,smul_eq_mul,← mul_assoc,
      mul_inv_cancel₀ h,one_mul,Si]
  have hc (i) : Continuous (g i) := by unfold g; fun_prop
  have hf : Continuous (fun t => ∑ i, g i t) := continuous_finsetSum _ fun i _ => hc i
  simp_rw [he]
  rw [← integral_finsetSum (fun i _ => (hc i).intervalIntegrable ..)]
  apply (abs_integral_le_integral_abs ht).trans
  have hm (t : ℝ) (h : 0 < t) (i) : t * g i t = Real.sin (t*E i)*c i := by
    unfold g
    by_cases he : E i=0
    · simp [he]
    rw [Real.sinc_of_ne_zero (mul_ne_zero h.ne' he)]
    field_simp
  apply le_trans (integral_mono_on_of_le_Ioo ht (hf.abs.intervalIntegrable ..)
    (intervalIntegrable_const (c:=b)) ?_)
  · simp [mul_comm]
  intro t ht
  apply le_of_mul_le_mul_left _ ht.1
  rw [← abs_of_pos ht.1,← abs_mul,abs_of_pos ht.1,Finset.mul_sum,mul_comm t]
  simp only [hm t ht.1]
  exact h t ht.1 ht.2.le

def endPoint (b : BasisOn J ω D) (T : ℝ) := 2 + T * ∑ i, b.E i
def low (b : BasisOn J ω D) (T : ℝ) (i : Fin b.n) :=
  residual (endPoint b T) (T*b.E i)

theorem endPoint_big (b : BasisOn J ω D) (hT : 0 ≤ T) : 2 ≤ endPoint b T :=
  le_add_of_nonneg_right (mul_nonneg hT (Finset.sum_nonneg (fun i _ => b.good.nonneg i)))

theorem low_bounds (b : BasisOn J ω D) (hT : 0 ≤ T) (i : Fin b.n) :
    |low b T i| ≤ 3 ∧ |low b T i| * (T*b.E i) ≤ 4 :=
  filter_bound (mul_nonneg hT (b.good.nonneg i)) (endPoint_big b hT)
    ((mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ => b.good.nonneg j)
      (Finset.mem_univ i)) hT).trans (le_add_of_nonneg_left zero_le_two))

theorem filtered (ht : 0 ≤ 1+2*J) (hu : 0 ≤ -J) (hl : Local ω)
    (b : BasisOn J ω D) (ha : Aᴴ=A) (hn : scale A ≤ 2)
    (hf : region (box x r) ⊆ D) (hg : region (box y r) ⊆ D)
    (hd : r+1 < dist x y) (hT : 0 ≤ T) :
    (∑ i, product b A x y i) ≤ (∑ i, low b T i * product b A x y i) + 4*toll r T*T := by
  have hh := finite_sine (product b A x y) b.E hT (b:=2*toll r T)
    fun _ he h => sine ht hu hl b ha hn hf hg hd he.le h
  simp only [low,residual,sub_mul,one_mul,Finset.sum_sub_distrib,div_mul_eq_mul_div,
    ← Finset.sum_div]
  have hs := Si_large (endPoint_big b hT)
  have hs' : 0 < Si (endPoint b T) := by linarith
  suffices (∑ i, Si (T*b.E i)*product b A x y i) / Si (endPoint b T) ≤ 4*toll r T*T by
    linarith
  rw [div_le_iff₀ hs']
  apply (abs_le.mp hh).2.trans
  have he : 0 ≤ toll r T := by unfold toll; positivity
  nlinarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ toll r T*T by positivity)]

end Nematic.Velocity
