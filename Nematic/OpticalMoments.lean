module

public import Nematic.Windows
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Ordered limits of the microscopic even moments
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Response

open Matrix
open scoped InnerProductSpace


def curvature (e : Spatial) (z : Cell) := -(coord e z)^2 / 2

theorem wave_tangent (e : Spatial) (x : Cell) :
    Tendsto (fun p => (wave e p x - 1) / p^2) (𝓝[>] (0:ℝ)) (𝓝 (curvature e x)) := by
  let r := coord e x
  have h : Tendsto (fun p : ℝ => p⁻¹ * Real.sin (p*(r/2))) (𝓝[>] 0) (𝓝 (r/2)) := by
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (r/2)).sin.tendsto_slope_zero.mono_left
      (nhdsGT_le_nhdsNE 0))
  have ht := (h.pow 2).const_mul (-2)
  rw [show (-2:ℝ)*(r/2)^2 = curvature e x by unfold curvature r; ring] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with p hp
  change 0 < p at hp
  have he := Real.cos_sub_cos (p*r) 0
  rw [Real.cos_zero,add_zero,sub_zero,mul_div_assoc] at he
  rw [wave,show coord e x = r from rfl,he]
  field_simp

theorem curvature_bound (e : Spatial) (j : ℕ) (z : Cell) (hz : z ∈ cube (2*j+1)) :
    |curvature e z| ≤ (2*(|e.1|+|e.2|)^2) * ((j:ℝ)+1)^2 := by
  rw [in_cube] at hz
  have h1 : |(z.1:ℝ)| ≤ ((2*j+1:ℕ):ℝ) := by exact_mod_cast abs_le.mpr ⟨hz.1,hz.2.2.1⟩
  have h2 : |(z.2:ℝ)| ≤ ((2*j+1:ℕ):ℝ) := by exact_mod_cast abs_le.mpr ⟨hz.2.1,hz.2.2.2⟩
  have hb : |coord e z| ≤ (|e.1|+|e.2|) * (2*((j:ℝ)+1)) := by
    rw [coord,add_mul]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    push_cast at h1 h2
    gcongr <;> linarith
  rw [curvature,abs_div,abs_neg,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply le_trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hb 2) (by norm_num : (0:ℝ) ≤ 2))
  exact le_of_eq (by ring)

def windowMoment (J : ℝ) (ω : State) (A : Mat) (e : Spatial) (p : ℝ) (L j : ℕ) :=
  average L e p (kernelAt J ω A j) / p^2

def planeMoment (J : ℝ) (ω : State) (A : Mat) (e : Spatial) (p : ℝ) (j : ℕ) :=
  symbol (2*j+1) e p (kernelAt J ω A j) / p^2

def optic (J : ℝ) (ω : State) (a : C → ℝ) (e : Spatial) :=
  weighted J ω (generator a) (curvature e)

variable {J : ℝ} {ω : State}
variable (ht : 0 ≤ 1+2*J) (hu : 0 ≤ -J) (h : TI ω)
include ht hu h

theorem window_growth (A : Mat) (e : Spatial) (p : ℝ) (L : ℕ) :
    SpinKubo.Growth (windowMoment J ω A e p L) := by
  have he : windowMoment J ω A e p L =
      weighted J ω A (fun z => Spectral.overlap L z * wave e p z / p^2) := by
    funext j
    rw [windowMoment,average_eq (short_kernel ht hu h A j),Finset.sum_div,weighted]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [he]
  refine weighted_growth_bounded ht hu h A (show 0 ≤ 1/p^2 by positivity) fun z => ?_
  rw [abs_div,abs_mul,abs_of_nonneg (sq_nonneg p)]
  exact div_le_div_of_nonneg_right ((mul_le_of_le_one_left (abs_nonneg _) (overlap_bound _ _)).trans (wave_bound _ _ _))
    (sq_nonneg _)

theorem plane_growth (A : Mat) (e : Spatial) (p : ℝ) :
    SpinKubo.Growth (planeMoment J ω A e p) := by
  have he : planeMoment J ω A e p = weighted J ω A (fun z => wave e p z / p^2) := by
    funext j
    rw [planeMoment,symbol,Finset.sum_div,weighted]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [he]
  refine weighted_growth_bounded ht hu h A (show 0 ≤ 1/p^2 by positivity) fun z => ?_
  rw [abs_div,abs_of_nonneg (sq_nonneg p)]
  exact div_le_div_of_nonneg_right (wave_bound _ _ _) (sq_nonneg _)

theorem optic_growth (a : C → ℝ) (e : Spatial) : SpinKubo.Growth (optic J ω a e) :=
  weighted_growth ht hu h _ (by positivity) (curvature_bound e)

theorem to_plane (A : Mat) (e : Spatial) (p : ℝ) (j : ℕ) :
    Tendsto (fun L => windowMoment J ω A e p L j) atTop (𝓝 (planeMoment J ω A e p j)) :=
  (average_tendsto (short_kernel ht hu h A j) e p).div_const _

theorem to_optic (a : C → ℝ) (e : Spatial) (j : ℕ) :
    Tendsto (fun p => planeMoment J ω (generator a) e p j) (𝓝[>] 0) (𝓝 (optic J ω a e j)) := by
  let c := kernelAt J ω (generator a) j
  have hc : ∑ z ∈ cube (2*j+1), c z = 0 := comm_sum ht hu h a _
  have he (p) : planeMoment J ω (generator a) e p j =
      ∑ z ∈ cube (2*j+1), ((wave e p z - 1) / p^2) * c z := by
    change (∑ z ∈ cube (2*j+1), wave e p z * c z) / p^2 = _
    rw [← sub_zero (∑ z ∈ cube (2*j+1), wave e p z * c z),← hc,
      ← Finset.sum_sub_distrib,Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [he]
  exact tendsto_finsetSum _ fun z _ => (wave_tangent e z).mul_const (c z)

end Nematic.Response
