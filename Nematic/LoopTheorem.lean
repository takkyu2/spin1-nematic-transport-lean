module

public import Nematic.Angular
public import Nematic.Frozen
public import Nematic.Transport

/-!
# Macroscopic time-zero loop moments: cooling before the thermodynamic limit
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Loops

open Matrix

open OrderMean MeasureTheory Response

variable {U : Ultrafilter ℕ} {J K : ℝ} {ω : State} {L : ℕ → ℕ}
  {μ : Measure Axes}

theorem jensen (μ : Measure Axes) [IsProbabilityMeasure μ] :
    (∫ z, z.val.1^2 ∂μ) * Real.sqrt (∫ z, z.val.1^2 ∂μ) ≤ ∫ z, z.val.1^3 ∂μ := by
  let t := Real.sqrt (∫ z, z.val.1^2 ∂μ)
  have hp : t^2 = ∫ z, z.val.1^2 ∂μ := Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  have hi (q : ℕ) : Integrable (fun z : Axes => z.val.1^q) μ :=
    (show Continuous (fun z : Axes => z.val.1^q) by fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he : ∀ z : Axes, 3*t/2 * z.val.1^2 - t^3/2 ≤ z.val.1^3 := by
    intro z
    have ht : 0 ≤ t := Real.sqrt_nonneg _
    nlinarith only [mul_nonneg (sq_nonneg (z.val.1 - t)) (add_nonneg z.property.1.1 (show 0 ≤ t/2 by positivity))]
  have hh := integral_mono (((hi 2).const_mul (3*t/2)).sub (integrable_const (t^3/2))) (hi 3) he
  simp only [Pi.sub_apply] at hh
  rw [integral_sub ((hi 2).const_mul _) (integrable_const _),integral_const_mul,integral_const,
    probReal_univ,one_smul,← hp] at hh
  change (∫ z, z.val.1^2 ∂μ) * t ≤ _
  rw [← hp]
  linarith

theorem slice_limit (hu : Expands U) (hk : 0 < K) (ht : 0 ≤ K+2*J) (hj : 0 ≤ -J)
    (hs : Sequence J K L ω) (hμ : Law (joint U ω) μ) (q : ℕ) (hq : q = 2 ∨ q = 3) :
    Tendsto (slice J K q ∘ L) atTop (𝓝 ((angular q / oneWeight q) * ∫ z, z.val.1^q ∂μ)) := by
  have hm (n) := frozen_ground J K (L n)
  have hh := centered_limit hu hk ht hj hs.1 hs.2.1 hm hs.2.2 hμ q 0
  simp only [pow_zero,one_mul] at hh
  rw [angular_integral hu hk ht hj hs.1 hs.2.1 hm hs.2.2 hs.isotropic hμ q hq] at hh
  rw [div_mul_eq_mul_div]
  refine (hh.div_const (oneWeight q)).congr fun n => ?_
  rw [Function.comp_apply,slice,(occupation_limit (simple_torus (L n)) J K (Or.inr hq)).limUnder_eq,
    frozen_eq]

theorem loop_identities : LoopIdentities := by
  intro J K hk hl hu
  have hi := interior_of_ratio hk (by linarith : -1 < J/K) hu
  have ht : 0 ≤ K + 2*J := by linarith [(le_div_iff₀ hk).mp hl]
  refine ⟨fun M => ⟨?_,frozen_ground ..,?_,?_⟩,sublimit J K,?_⟩
  · intro w
    rw [frozen_eq]
    exact gibbs_limit ..
  · intro β hb
    rw [terms_zero (simple_torus M)]
    exact ⟨partition_pos ..,fun q hq =>
      ⟨(term_series (simple_torus M) J K β hq).summable,term_nonneg hi _ hb q⟩⟩
  · intro q hq
    have hh := occupation_limit (simple_torus M) J K (Or.inr hq)
    rw [slice,hh.limUnder_eq]
    exact hh
  intro L ω hs
  have hm := bulk_minimizes hi hs.bulk
  refine ⟨hm,hs.isotropic,fun U hx => ⟨exists_law (mixture hx hm hi),fun μ hμ => ?_⟩⟩
  have := hμ.1
  have ha : 15/2*bA ω = ∫ z, z.val.1^2 ∂μ := by rw [bA,bragg_law hm.1 hx hμ]; ring
  have hb : 3*bA ω = 2/5 * ∫ z, z.val.1^2 ∂μ := by rw [← ha]; ring
  rw [hb,ha]
  refine ⟨?_,rfl,?_,jensen μ⟩
  · convert slice_limit hx hk ht hi.1.le hs hμ 2 (Or.inl rfl) using 3
    norm_num [angular,weight_two]
  · convert slice_limit hx hk ht hi.1.le hs hμ 3 (Or.inr rfl) using 3
    norm_num [angular,weight_three]

end Nematic.Loops
