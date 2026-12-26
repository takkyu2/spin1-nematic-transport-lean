module

public import Nematic.UniformCurrent
public import Nematic.Transport

/-!
# The ordered optical density limit equals the uniform-current response
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Response

open Matrix
open scoped InnerProductSpace

open MeasureTheory

theorem optical_formula : OpticalFormula := by
  intro J K ω hk hl hu h
  obtain ⟨_,hm,ht,_⟩ := normalized_ground hk hl hu h
  have h0 := neg_nonneg.mpr hu.le
  refine ⟨sections_exist hm ht h0,fun s t a e =>
    ⟨fun ν hν => ?_,drude_unique ht h0 hm.1 s t a e,drude_limit ht h0 hm.1 s a e⟩⟩
  exact ⟨fun p _ => ⟨fun L => (window_limit ht h0 hm.1 s (generator_adj a) e p L).2 ν hν,
      (plane_limit ht h0 hm.1 s (generator_adj a) e p).2 ν hν⟩,
    (optical_limit ht h0 hm.1 s a e).2 ν hν,current_limit hm ht h0 s a e hν,
    optical_unique ht h0 hm.1 s t a e hν⟩

end Nematic.Response
