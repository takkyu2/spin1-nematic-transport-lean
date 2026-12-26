module

public import Nematic.Perron
public import Nematic.Density
public import Nematic.Bragg
public import Nematic.DirectionalDecay
public import Nematic.LoopTheorem
public import Nematic.OpticalFormula
public import Nematic.PacketZero
public import Nematic.BatchReflect
public import Nematic.BatchTile
public import Nematic.Component
public import Nematic.Quarter
public import Nematic.AxisPair
public import Nematic.SizeBias
public import Nematic.Consequences

/-!
# Spin transport, real-space correlations and loop moments
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic

theorem model_faithfulness : ModelFaithfulness := by
  refine ⟨spin_hermitian,spin_casimir,fun a b => ⟨spin_product a b,quad_formula a b⟩,
    fun L => ⟨simple_torus L,edge_count L,square_card L,torus_degree L⟩,?_⟩
  intro X _ E he J K
  exact ⟨hamiltonian_hermitian J K he,fun ψ => by
    rw [score_eq J K he _ (rep_pure ψ),moment_pure]⟩

theorem nonvacuity : Nonvacuity := fun J K =>
  ⟨fun _ _ => exists_ground J K,fun _ _ => exists_limit J K,exists_bulk J K,exists_minimizer J K⟩

theorem periodic : Periodic := fun _ _ hk ha hb _ =>
  bulk_minimizes (interior_of_ratio hk ha hb)

theorem bragg_intensity : BraggIntensity := fun _ h =>
  ⟨bragg_nonneg h.1,fun _ hf => bragg_le h.1 hf,bragg_limit h⟩

theorem optical_formula : Response.OpticalFormula := Response.optical_formula

theorem transport : Response.Transport := Response.transport

theorem pair_transport : PairTransport := Response.pair_transport

theorem spin_decay : Velocity.SpinDecay := Velocity.spin_decay

theorem directional_decay : Velocity.DirectionalDecay := Velocity.directional_decay

theorem loop_identities : Loops.LoopIdentities := Loops.loop_identities

theorem order_half : EndpointOrder := fun _ _ hk hr _ h => Region.start_half hk hr h

theorem order_terminal : TerminalOrder := Region.quarter

theorem component_intensity : ComponentIntensity := Components.component_intensity

theorem broad_order : BroadOrder := Region.broad

theorem refined_order : RefinedOrder := Region.refined

theorem observable_bounds : ObservableBounds := Region.observable

theorem slice_tail : SliceTail := Loops.slice_tail_of_order refined_order

theorem large_slice : LargeSlice := Loops.large_slice_of_tail slice_tail

end Nematic
