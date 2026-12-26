module

public import Nematic.IsotropicDrude
public import Nematic.PointGroup
public import Nematic.Perron

/-!
# Optical spin response of all translation-invariant density minimizers
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Response

open Matrix
open scoped InnerProductSpace

open OrderMean MeasureTheory

theorem normalized_ground {J K : ℝ} {ω : State} (hk : 0 < K) (hl : -1/2 ≤ J/K) (hu : J/K < 0)
    (h : Bulk J K ω ∨ Minimizes J K ω) :
    Minimizes J K ω ∧ Minimizes (J/K) 1 ω ∧ 0 ≤ 1+2*(J/K) ∧ Interior (J/K) 1 := by
  have hm : Minimizes J K ω := h.elim (bulk_minimizes (interior_of_ratio hk (by linarith) hu)) id
  exact ⟨hm,hm.normalized hk,by linarith,by constructor <;> linarith⟩

theorem transport : Transport := by
  intro J K ω hk hl hu h
  obtain ⟨hm,hn,ht,hj⟩ := normalized_ground hk hl hu h
  refine ⟨hm,sections_exist hn ht (by linarith),fun U hx =>
    ⟨exists_law (mixture hx hn hj),fun μ hlaw =>
      ⟨bragg_law hn.1 hx hlaw,fun s e he => ⟨w1_sum hn ht hu hx hlaw s he,fun a =>
        ⟨w1 hn ht hu hx hlaw s a he,fun hi ha => isotropic_drude hn ht hu hi s ha he⟩⟩⟩⟩⟩

end Nematic.Response
