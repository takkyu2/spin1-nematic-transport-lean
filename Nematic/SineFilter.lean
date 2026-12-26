module

public import Nematic.ModeNorm
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A finite sine filter with explicit control at small and large energies
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Velocity

open NormedSpace
open scoped Matrix.Norms.L2Operator


open MeasureTheory intervalIntegral

def Si (x : ℝ) := ∫ u in (0:ℝ)..x, Real.sinc u

variable {x y : ℝ}

theorem Si_deriv (x : ℝ) : HasDerivAt Si (Real.sinc x) x :=
  integral_hasDerivAt_right (Real.continuous_sinc.intervalIntegrable ..)
    (Real.continuous_sinc.stronglyMeasurableAtFilter _ _) Real.continuous_sinc.continuousAt

theorem Si_zero : Si 0 = 0 := by simp [Si]

theorem mono' {D : Set ℝ} (hd : Convex ℝ D) {f g : ℝ → ℝ}
    (hf : ∀ u ∈ D, HasDerivAt f (g u) u) (hg : ∀ u ∈ D, 0 ≤ g u) : MonotoneOn f D := by
  have h : DifferentiableOn ℝ f D := fun u hu => (hf u hu).differentiableAt.differentiableWithinAt
  apply monotoneOn_of_deriv_nonneg hd h.continuousOn (h.mono interior_subset)
  intro u hu
  rw [(hf _ (interior_subset hu)).deriv]
  exact hg _ (interior_subset hu)

theorem Si_small (hx : 0 ≤ x) : x-x^3/18 ≤ Si x ∧ Si x ≤ x := by
  have hl : MonotoneOn (fun u => Si u - (u-u^3/18)) (Set.Ici 0) := by
    apply mono' (convex_Ici 0) (g:=fun u => Real.sinc u - (1 - 3*u^2/18))
    · intro u _
      simpa using (Si_deriv u).fun_sub ((hasDerivAt_id' u).fun_sub (((hasDerivAt_id' u).pow 3).div_const 18))
    intro u hu
    rcases (show 0 ≤ u from hu).eq_or_lt with h|h
    · subst u; norm_num
    rw [sub_nonneg,Real.sinc_of_ne_zero h.ne',le_div_iff₀ h]
    linarith only [Real.sin_ge_sub_cube h.le]
  have hh := integral_mono_on hx (Real.continuous_sinc.intervalIntegrable ..)
    (intervalIntegrable_const (c:=(1:ℝ)) (μ:=MeasureTheory.volume)) (fun u _ => (abs_le.mp (Real.abs_sinc_le_one u)).2)
  refine ⟨?_,by simpa [Si] using hh⟩
  have he := hl Set.self_mem_Ici (Set.mem_Ici.mpr hx) hx
  simpa [Si_zero] using he

theorem Si_tail (hx : 0 < x) (hy : x ≤ y) : |Si y-Si x| ≤ 2/x := by
  have hm (s : ℝ) (hs : |s| ≤ 1) :
      MonotoneOn (fun u => s*Si u + (s*Real.cos u - 1)/u) (Set.Ioi 0) := by
    apply mono' (convex_Ioi 0) (g:=fun u => (1-s*Real.cos u)/u^2)
    · intro u hu
      have hn : u ≠ 0 := ne_of_gt hu
      have h := ((Si_deriv u).const_mul s).add
        ((((Real.hasDerivAt_cos u).const_mul s).sub_const 1).div (hasDerivAt_id' u) hn)
      convert h using 1
      rw [Real.sinc_of_ne_zero hn]
      field_simp
      ring
    intro u _
    apply div_nonneg _ (sq_nonneg _)
    have hh := mul_le_mul hs (Real.abs_cos_le_one u) (abs_nonneg _) zero_le_one
    rw [← abs_mul,one_mul] at hh
    exact sub_nonneg.mpr (abs_le.mp hh).2
  have hb (s : ℝ) (hs : |s| ≤ 1) : -2/x ≤ s*Si y-s*Si x := by
    have h := hm s hs hx (hx.trans_le hy) hy
    have he (u) : |s*Real.cos u| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul hs (Real.abs_cos_le_one u) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hl := div_le_div_of_nonneg_right
      (show (-2:ℝ) ≤ s*Real.cos x-1 by linarith only [(abs_le.mp (he x)).1]) hx.le
    have hu := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (abs_le.mp (he y)).2) (hx.le.trans hy)
    linarith only [hl,hu,h]
  simp only [neg_div] at hb
  rw [abs_le]
  constructor <;> linarith only [hb 1 (by norm_num),hb (-1) (by norm_num)]

theorem Si_large (hy : 2 ≤ y) : 1/2 ≤ Si y := by
  linarith only [(abs_le.mp (Si_tail (by norm_num : (0:ℝ)<2) hy)).1,
    (Si_small (by norm_num : (0:ℝ)≤2)).1]

def residual (y x : ℝ) := 1 - Si x / Si y

theorem filter_bound (hx : 0 ≤ x) (hy : 2 ≤ y) (hxy : x ≤ y) :
    |residual y x| ≤ 3 ∧ |residual y x| * x ≤ 4 := by
  have hs := Si_large hy
  have hp : 0 < Si y := by linarith
  rw [residual,← div_self hp.ne',← sub_div,abs_div,
    abs_of_pos hp]
  have h2 : |Si y-Si x| * x ≤ 2 := by
    rcases hx.eq_or_lt with h|h
    · rw [← h,mul_zero]; norm_num
    exact (le_div_iff₀ h).mp (Si_tail h hxy)
  refine ⟨?_,by rw [div_mul_eq_mul_div,div_le_iff₀ hp]; linarith⟩
  rw [div_le_iff₀ hp]
  rcases le_total x 2 with h|h
  · have hi := Si_small hx
    have hl : 0 ≤ x-x^3/18 := by nlinarith [mul_nonneg hx (show 0 ≤ 4-x^2 by nlinarith)]
    rw [abs_le]; constructor <;> linarith
  have ht := mul_le_mul_of_nonneg_left h (abs_nonneg (Si y-Si x))
  linarith

end Nematic.Velocity
