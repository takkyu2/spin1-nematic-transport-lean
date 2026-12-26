module

public import Nematic.MixWard

/-!
# Directional Drude bound in the original mixture and the spin sum rule
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Response

open Matrix
open scoped InnerProductSpace

open OrderMean MeasureTheory

theorem gainAxis_continuous (a : C → ℝ) : Continuous (gainAxis a) := by
  unfold gainAxis cross
  fun_prop

theorem gainAxis_sum (z : Axes) :
    ∑ j, gainAxis (basisDir j) z = 4 * z.val.1^2 := by
  have h (j : C) : gainAxis (basisDir j) z = 2*z.val.1^2 * (1 - z.val.2 j ^ 2) := by
    rw [gainAxis,cross_sq,z.property.2]
    simp [basisDir,ite_mul,ite_pow]
  simp only [h,← Finset.mul_sum,Finset.sum_sub_distrib,z.property.2,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num [C]
  ring

variable {J : ℝ} {ω : State} {U : Ultrafilter ℕ} {μ : Measure Axes}

theorem gain_sum (h : TI ω) (hx : Expands U) (hl : Law (joint U ω) μ) :
    ∑ j, directional (joint U ω) (basisDir j) = 30 * bA ω := by
  have := hl.1
  have hi (j) : Integrable (gainAxis (basisDir j)) μ :=
    (gainAxis_continuous _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp_rw [directional_law hl]
  rw [← integral_finsetSum _ (fun j _ => hi j)]
  simp_rw [gainAxis_sum]
  rw [integral_const_mul,bA,bragg_law h hx hl]
  ring

theorem drude_direction (hm : Minimizes J 1 ω) (ht : 0 ≤ 1+2*J) (hu : J < 0)
    (hx : Expands U) (s : Sections J ω) (a : C → ℝ) {e : Spatial} (he : UnitDir e) :
    directional (joint U ω) a ≤ drude s a e := by
  have h0 := neg_nonneg.mpr hu.le
  have hj := interior_of_ratio (K:=1) (J:=J) (by norm_num) (by rw [div_one]; linarith)
    (by simpa using hu)
  apply ge_of_tendsto (drude_limit ht h0 hm.1 s a e).2.1
  filter_upwards [self_mem_nhdsWithin] with ν hν
  exact mixed_ward ht h0 hm.1 (base_joint U ω) (mixture hx hm hj) a he s hν

theorem w1 (hm : Minimizes J 1 ω) (ht : 0 ≤ 1+2*J) (hu : J < 0)
    (hx : Expands U) (hl : Law (joint U ω) μ) (s : Sections J ω)
    (a : C → ℝ) {e : Spatial} (he : UnitDir e) :
    (∫ z, gainAxis a z ∂μ) ≤ drude s a e := by
  rw [← directional_law hl]
  exact drude_direction hm ht hu hx s a he

theorem w1_sum (hm : Minimizes J 1 ω) (ht : 0 ≤ 1+2*J) (hu : J < 0)
    (hx : Expands U) (hl : Law (joint U ω) μ) (s : Sections J ω)
    {e : Spatial} (he : UnitDir e) :
    30 * bA ω ≤ ∑ i, drude s (basisDir i) e := by
  rw [← gain_sum hm.1 hx hl]
  exact Finset.sum_le_sum fun i _ => drude_direction hm ht hu hx s (basisDir i) he

end Nematic.Response
