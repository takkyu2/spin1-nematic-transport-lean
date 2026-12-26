module

public import Nematic.OpticalMoments

/-!
# Existence, spectral representation and uniqueness of the ordered optical limit
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Response

open Matrix
open scoped InnerProductSpace

open SpinKubo MeasureTheory

variable {J : ℝ} {ω : State}

theorem rep_limit {ι : Type} {l : Filter ι} [l.NeBot] {ma : ι → ℕ → ℝ} {fa : ι → ℝ → ℝ}
    {m : ℕ → ℝ} (ha : ∀ᶠ i in l, Represents (ma i) (fa i))
    (hm : ∀ j, Tendsto (fun i => ma i j) l (𝓝 (m j))) (hg : Growth m) :
    Represents m (fun ν => limUnder l fun i => fa i ν) ∧
    ∀ ν, 0 < ν → Tendsto (fun i => fa i ν) l (𝓝 (limUnder l fun i => fa i ν)) := by
  obtain ⟨f,⟨hs,μ,hμ,hf⟩,he⟩ := represents_limit ha hm hg
  refine ⟨⟨fun c hc ν hν n => ?_,μ,hμ,fun ν hν => ?_⟩,fun ν hν => ?_⟩
  · dsimp only; rw [(he ν hν).limUnder_eq]
    exact hs c hc ν hν n
  · dsimp only; rw [(he ν hν).limUnder_eq,hf ν hν]
  · rw [(he ν hν).limUnder_eq]; exact he ν hν

theorem strengths_nonneg (s : Sections J ω) (A : Mat) (e : Spatial) (p : ℝ) (L : ℕ)
    (D : Domain) (i : Fin (s D).n) : 0 ≤ strengths s A e p L D i := by
  have := (s D).good.nonneg i
  have := volume_pos L
  unfold strengths weight; dsimp only; positivity

variable (ht : 0 ≤ 1+2*J) (hu : 0 ≤ -J) (h : TI ω)
include ht hu h

theorem match_window (s : Sections J ω) {A : Mat} (ha : Aᴴ = A) (e : Spatial) (p : ℝ)
    (L j : ℕ) : ∀ᶠ D in (atTop : Filter Domain),
      moments (strengths s A e p L D) (squares (s D).E) j = windowMoment J ω A e p L j := by
  filter_upwards [probe_match ht hu h s ha (square L) (wave e p) j,
    probe_match ht hu h s ha (square L) (sine e p) j] with D h1 h2
  unfold probeMoment at h1 h2
  rw [windowMoment,average,← h1,← h2]
  simp only [moments,strengths,← Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem window_limit (s : Sections J ω) {A : Mat} (ha : Aᴴ = A) (e : Spatial) (p : ℝ)
    (L : ℕ) :
    Represents (windowMoment J ω A e p L) (windowCurve s A e p L) ∧
    ∀ ν, 0 < ν → Tendsto (fun D => finite s A e p L D ν) atTop (𝓝 (windowCurve s A e p L ν)) :=
  rep_limit (ma:=fun D => moments (strengths s A e p L D) (squares (s D).E))
    (fa:=finite s A e p L) (Eventually.of_forall fun D =>
      represents_discrete (strengths_nonneg s A e p L D) fun i => sq_nonneg ((s D).E i))
    (fun j => tendsto_const_nhds.congr' ((match_window ht hu h s ha e p L j).mono fun _ he => he.symm))
    (window_growth ht hu h A e p L)

theorem plane_limit (s : Sections J ω) {A : Mat} (ha : Aᴴ = A) (e : Spatial) (p : ℝ) :
    Represents (planeMoment J ω A e p) (planeCurve s A e p) ∧
    ∀ ν, 0 < ν → Tendsto (fun L => windowCurve s A e p L ν) atTop (𝓝 (planeCurve s A e p ν)) :=
  rep_limit (Eventually.of_forall fun L => (window_limit ht hu h s ha e p L).1)
    (to_plane ht hu h A e p) (plane_growth ht hu h A e p)

theorem optical_limit (s : Sections J ω) (a : C → ℝ) (e : Spatial) :
    Represents (optic J ω a e) (optical s a e) ∧
    ∀ ν, 0 < ν → Tendsto (fun p => planeCurve s (generator a) e p ν) (𝓝[>] 0) (𝓝 (optical s a e ν)) :=
  rep_limit (Eventually.of_forall fun p => (plane_limit ht hu h s (generator_adj a) e p).1)
    (to_optic ht hu h a e) (optic_growth ht hu h a e)

theorem drude_limit (s : Sections J ω) (a : C → ℝ) (e : Spatial) :
    0 ≤ drude s a e ∧ Tendsto (optical s a e) (𝓝[>] 0) (𝓝 (drude s a e)) ∧
      ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ (Set.Iic 0) = 0 ∧
        ∀ ν, 0 < ν → optical s a e ν = drude s a e + ∫ E, ν^2/(ν^2+E^2) ∂μ := by
  obtain ⟨d,hd,hl,hr⟩ := (optical_limit ht hu h s a e).1.decompose
  rw [drude,hl.limUnder_eq]
  exact ⟨hd,hl,hr⟩

theorem optical_unique (s t : Sections J ω) (a : C → ℝ) (e : Spatial) {ν : ℝ} (hν : 0 < ν) :
    optical s a e ν = optical t a e ν := by
  have hs := (optical_limit ht hu h s a e).1.1
  have ht' := (optical_limit ht hu h t a e).1.1
  exact tendsto_nhds_unique (tendsto_const_nhds (x:=optical s a e ν) (f:=(atTop : Filter ℕ)))
    (tendsto_of_moments (Eventually.of_forall fun _ => hs)
      (fun _ => tendsto_const_nhds) (optic_growth ht hu h a e) ht' hν)

theorem drude_unique (s t : Sections J ω) (a : C → ℝ) (e : Spatial) :
    drude s a e = drude t a e := by
  refine tendsto_nhds_unique ((drude_limit ht hu h s a e).2.1.congr' ?_)
    (drude_limit ht hu h t a e).2.1
  filter_upwards [self_mem_nhdsWithin] with ν hν
  exact optical_unique ht hu h s t a e hν

end Nematic.Response
