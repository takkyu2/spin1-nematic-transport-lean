module

public import Nematic.Tangent
public import Nematic.Green
public import Nematic.Detection
public import Nematic.PointGroup

/-!
# Signed Fourier masks and the atom at zero
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Spectral

open Finset

variable {ω : State} {S M : Functional} {W R : Symbol} {ν B J : ℝ}

theorem varying_atom (h : TI ω) (hs : Spectrum (qCorr ω 0) S) (hm : Spectrum (stiffness ω) M)
    (ht : Trig W) (hw : W 1 ≤ ν) (hp : 0 ≤ ν)
    (hb : ∀ n, M (highPass n * W) ≤ B) :
    S W ≤ B + ν * (bragg ω/20) := by
  have htend : Tendsto (fun ε : ℝ => B + (ν+ε) * (bragg ω / 20)) (𝓝[>] 0)
      (𝓝 (B + ν * (bragg ω/20))) := by
    have hf : Continuous (fun ε : ℝ => B + (ν+ε) * (bragg ω/20)) := by fun_prop
    have hi := hf.continuousWithinAt (x:=0) (s:=Set.Ioi 0)
    simpa only [add_zero] using hi.tendsto
  refine ge_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin] with ε he
  have ha : 0 < ν+ε := add_pos_of_nonneg_of_pos hp he
  have hu : ((ν+ε)⁻¹ • W) 1 ≤ 1 := by
    rw [ContinuousMap.smul_apply,smul_eq_mul,inv_mul_le_iff₀ ha,mul_one]
    exact hw.trans (le_add_of_nonneg_right (le_of_lt (show 0 < ε from he)))
  have hx := zero_mode h hs hm (ht.scale (ν+ε)⁻¹) hu (B:=(ν+ε)⁻¹*B)
    fun n => by
      rw [mul_smul_comm,map_smul,smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hb n) (inv_pos.mpr ha).le
  rw [map_smul,smul_eq_mul,← mul_sub] at hx
  have hz := mul_le_mul_of_nonneg_left hx ha.le
  rw [← mul_assoc,mul_comm (ν+ε),mul_assoc,mul_inv_cancel_left₀ ha.ne'] at hz
  linarith only [hz]

def massAt (u w : ℝ) : Symbol := u • (1-gamma) + w • (1+gamma)

theorem massAt_apply (u w : ℝ) (k : Zone) :
    massAt u w k = u*(1-gamma k) + w*(1+gamma k) := by simp [massAt]; ring

theorem massAt_nn {u w : ℝ} (hu : 0 ≤ u) (hw : 0 ≤ w) (k : Zone) :
    0 ≤ massAt u w k := by
  rw [massAt_apply]
  have hg := abs_le.mp (g_bound k)
  exact add_nonneg (mul_nonneg hu (by linarith)) (mul_nonneg hw (by linarith))

theorem majorant_eq (hs : PointGroup.Symmetric ω) (J : ℝ) (k : Zone) :
    majorant J ω k = 4 * Real.sqrt (1-gamma k) * Real.sqrt
        (3/4 * massAt (lowCoeff J 1 ω false) (highCoeff J 1 ω false) k) := by
  change Real.sqrt (3/4*(infiniteDispersion _ _ k * infiniteDispersion _ _ k)) = _
  rw [dispersion_flat (fun _ => rfl) (fun _ => rfl),dispersion_flat (hs.low J 1) (hs.high J 1),
    one_mul,zero_mul,add_zero,← massAt_apply]
  have hg := sub_nonneg.mpr (abs_le.mp (g_bound k)).2
  conv_rhs => rw [mul_assoc,← Real.sqrt_mul hg]
  have he : (4:ℝ) = Real.sqrt 16 := by rw [show (16:ℝ)=4^2 by norm_num,Real.sqrt_sq (by norm_num)]
  conv_rhs => lhs; rw [he]
  rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 16)]
  congr 1
  ring

theorem signed_filter (h : Minimizes J 1 ω) (ht : 0 ≤ 1+2*J) (hu : 0 ≤ -J)
    (hs : PointGroup.Symmetric ω) (hspec : Spectrum (qCorr ω 0) S)
    (hw : Trig W) (hw1 : W 1 ≤ ν) (hν : 0 ≤ ν)
    (hr : ∀ k, 0 ≤ R k)
    (hm : ∀ k, Real.sqrt (3/4 * massAt (lowCoeff J 1 ω false)
      (highCoeff J 1 ω false) k) * W k ≤ R k) :
    S W ≤ green R + ν * (bragg ω/20) := by
  obtain ⟨M,hM,hbound⟩ := infrared h ht hu
  refine varying_atom h.1 hspec hM hw hw1 hν fun n => ?_
  let H := W ⊔ 0
  have hH (k : Zone) : 0 ≤ H k := le_max_right _ _
  refine (hM.inc _ (highPass n * H) fun k => mul_le_mul_of_nonneg_left
      (show W k ≤ H k from le_max_left _ _) (highPass_nn n k)).trans ?_
  apply (hbound _ fun k => mul_nonneg (highPass_nn n k) (hH k)).trans
  apply ge_of_tendsto (green_odd R)
  filter_upwards [eventually_ge_atTop n] with i hi
  apply uniform_inc
  intro k
  rw [ContinuousMap.mul_apply,ContinuousMap.mul_apply,ContinuousMap.mul_apply,majorant_eq hs]
  have hm' : Real.sqrt (3/4 * massAt (lowCoeff J 1 ω false) (highCoeff J 1 ω false) k)
      * H k ≤ R k := by
    rcases le_total 0 (W k) with hx|hx
    · rw [show H k = W k from max_eq_left hx]; exact hm k
    · rw [show H k = 0 from max_eq_right hx,mul_zero]
      exact hr k
  apply le_trans _ (mul_le_mul_of_nonneg_right (binPoly_bound (show n ≤ 2*i+1 by omega) k) (hr k))
  have hz := mul_le_mul_of_nonneg_left hm'
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (highPass_nn n k)) (Real.sqrt_nonneg (1-gamma k)))
  linarith only [hz]

end Nematic.Spectral
