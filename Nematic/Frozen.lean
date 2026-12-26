module

public import Nematic.LoopRotation
public import Nematic.OrderRotation

/-!
# Local states defined by the same closed-history trace as the loop law
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Loops

open Matrix

open OrderMean

variable {X : Type} [Fintype X] {E : Bonds X} {J K : ℝ} {ω : State} {L : ℕ → ℕ}

theorem gibbsRe_limit (h : Simple E) (J K : ℝ) (A : Op X) :
    Tendsto (fun β => gibbsRe E J K β A) atTop (𝓝 (moment (cold h J K) A).re) := by
  apply (thermal_limit (drive_hermitian h J K) A).congr
  intro β
  rw [gibbsRe,(thermal_series (drive_hermitian h J K) A β).tsum_eq,terms_zero h]

theorem gibbs_limit (h : Simple E) (J K : ℝ) (w : Word X) :
    Tendsto (fun β => gibbs E J K β w) atTop (𝓝 (cold h J K w)) := by
  have hr : Rep (cold h J K) := ensemble_family (high_normal _)
  have hh := (Complex.continuous_ofReal.continuousAt.tendsto.comp
    (gibbsRe_limit h J K (wordOp w))).add ((Complex.continuous_ofReal.continuousAt.tendsto.comp
      (gibbsRe_limit h J K ((-Complex.I) • wordOp w))).const_mul Complex.I)
  rw [moment_smul,hr.word,neg_mul,Complex.neg_re,Complex.I_mul_re,
    neg_neg,mul_comm,Complex.re_add_im] at hh
  exact hh

theorem frozen_eq (J K : ℝ) (M : ℕ) : frozen J K M = cold (simple_torus M) J K :=
  funext fun w => (gibbs_limit (simple_torus M) J K w).limUnder_eq

theorem frozen_ground (J K : ℝ) (M : ℕ) : Ground J K (torus M).edges (frozen J K M) := by
  rw [frozen_eq]
  exact cold_ground ..

theorem Sequence.bulk (h : Sequence J K L ω) : Bulk J K ω :=
  ⟨L,h.1,h.2.1,fun n => frozen J K (L n),fun _ => frozen_ground ..,h.2.2⟩

theorem Sequence.isotropic (h : Sequence J K L ω) : Isotropic ω := by
  intro R hr
  funext w
  have ha := (continuous_turn R w).continuousAt.tendsto.comp h.2.2
  apply tendsto_nhds_unique ha
  apply (tendsto_pi_nhds.mp h.2.2 w).congr
  intro n
  simp only [Function.comp_apply,← turn_map,frozen_eq,cold_turn _ hr]

theorem sublimit (J K : ℝ) (L : ℕ → ℕ) (hl : Tendsto L atTop atTop)
    (he : ∀ n, Even (L n+3)) :
    ∃ (u : ℕ → ℕ) (ω : State), StrictMono u ∧ Sequence J K (L ∘ u) ω := by
  obtain ⟨ω,_,u,hu,hw⟩ := (table_compact Cell).tendsto_subseq
    (x := fun n w => frozen J K (L n) (relabel (project (L n)) w)) (fun n w _ => by
      rw [Metric.mem_closedBall,dist_zero_right]
      exact ensemble_bound (frozen_ground J K _).1 _)
  exact ⟨u,ω,hu,hl.comp hu.tendsto_atTop,fun _ => he _,hw⟩

end Nematic.Loops
