module

public import Nematic.OrderAxis
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Probability law of the unoriented axis and strength
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.OrderMean

open MeasureTheory
open scoped ENNReal

instance compactAxes : CompactSpace Axes := by
  suffices IsCompact {z : ℝ × (C → ℝ) | z.1 ∈ Set.Icc (0:ℝ) 1 ∧ (∑ i, z.2 i ^ 2) = 1} from
    isCompact_iff_compactSpace.mp this
  let B := Set.univ.pi (fun _ : C => Set.Icc (-1:ℝ) 1)
  have hc : IsCompact B := isCompact_univ_pi fun _ => isCompact_Icc
  apply ((isCompact_Icc (a:=(0:ℝ)) (b:=1)).prod hc).of_isClosed_subset
  · exact (isClosed_Icc.preimage continuous_fst).inter
      (isClosed_eq (show Continuous (fun z : ℝ × (C → ℝ) => ∑ i, z.2 i ^ 2) by fun_prop)
        continuous_const)
  intro z hz
  refine ⟨hz.1,fun i _ => ?_⟩
  have hv := Finset.single_le_sum (f:=fun j : C => z.2 j ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  rw [hz.2] at hv
  constructor <;> nlinarith

theorem mon_cont (l : List Ind) : Continuous (fun z : Axes => mon z l) := by
  have ht : Continuous (fun z : Axes => (l.map (axis z.val.1 z.val.2)).prod) := by
    induction l with
    | nil => simp only [List.map_nil,List.prod_nil]; exact continuous_const
    | cons i l ih =>
      simp only [List.map_cons,List.prod_cons]
      refine Continuous.mul ?_ ih
      unfold axis
      split <;> fun_prop
  exact Complex.continuous_re.comp ht

theorem prob_mix {X : Type} [MeasurableSpace X] (μ ν : ProbabilityMeasure X)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b=1) :
    IsProbabilityMeasure (ENNReal.ofReal a • (μ : Measure X) + ENNReal.ofReal b • (ν : Measure X)) := by
  constructor
  simp [← ENNReal.ofReal_add ha hb,h]

def integrals (μ : ProbabilityMeasure Axes) (l : List Ind) :=
  ∫ z, mon z l ∂(μ : Measure Axes)

theorem integrals_continuous : Continuous integrals := by
  apply continuous_pi
  intro l
  exact ProbabilityMeasure.continuous_integral_continuousMap
    (⟨_,mon_cont l⟩ : ContinuousMap Axes ℝ)

theorem mon_integrable (μ : Measure Axes) [IsFiniteMeasure μ] (l : List Ind) :
    Integrable (fun z => mon z l) μ := (mon_cont l).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

theorem moment_convex : Convex ℝ (Set.range integrals) := by
  rintro _ ⟨μ,rfl⟩ _ ⟨ν,rfl⟩ a b ha hb h
  refine ⟨⟨_,prob_mix μ ν ha hb h⟩,?_⟩
  funext l
  change ∫ z, mon z l ∂(ENNReal.ofReal a • (μ : Measure Axes) +
    ENNReal.ofReal b • (ν : Measure Axes)) = _
  rw [integral_add_measure ((mon_integrable (μ : Measure Axes) l).smul_measure ENNReal.ofReal_ne_top)
    ((mon_integrable (ν : Measure Axes) l).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure,integral_smul_measure,ENNReal.toReal_ofReal ha,ENNReal.toReal_ofReal hb]
  rfl

theorem exists_law {M : Joint Cell} {J K : ℝ}
    (hm : M ∈ closedConvexHull ℝ (components J K)) : ∃ μ, Law M μ := by
  let f := fun M : Joint Cell => fun l => (M [] l).re
  have hc := (isCompact_range integrals_continuous).isClosed
  have ht : f M ∈ Set.range integrals := by
    refine (closedConvexHull_min (t := f ⁻¹' Set.range integrals) ?_ ?_
      (hc.preimage (show Continuous f by unfold f; fun_prop))) hm
    · rintro _ ⟨η,p,n,hη,hp,hn,_,rfl⟩
      let z : Axes := ⟨(p,n),hp,hn⟩
      refine ⟨⟨Measure.dirac z,Measure.dirac.isProbabilityMeasure⟩,?_⟩
      funext l
      change (∫ x, mon x l ∂Measure.dirac z) = (canonical η p n [] l).re
      rw [integral_dirac,canonical,hη.1.1.unit,one_mul]
      rfl
    intro x hx y hy a b ha hb hab
    have he : f (a • x + b • y) = a • f x + b • f y := by
      funext l
      simp only [f,Pi.add_apply,Pi.smul_apply,Complex.add_re,Complex.smul_re]
    change f (a • x + b • y) ∈ Set.range integrals
    rw [he]
    exact moment_convex (x:=f x) (y:=f y) hx hy ha hb hab
  obtain ⟨μ,hμ⟩ := ht
  exact ⟨(μ : Measure Axes),inferInstance,fun l => (congrFun hμ l).symm⟩

end Nematic.OrderMean
