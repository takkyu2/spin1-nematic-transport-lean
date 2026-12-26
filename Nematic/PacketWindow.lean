module

public import Nematic.Packet

/-!
# Microscopic realization of the signed infrared test on a minimizing state
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Response

open Matrix
open scoped InnerProductSpace

open Patch Spectral

variable {J : ℝ} {ω : State} {D : Domain} {A : Mat} {U V : Fields}

theorem Minimum.linear_response (h : Minimum J ω)
    (ha : ∀ i j, (A i j).im = 0) (hs : Aᴴ = A) (v : Space D → ℝ)
    (hv : ∀ x, ¬core D x → v x = 0) {B : Op (Space D)} (hb : B ∈ interior (core D)) :
    2 * form J ω false (source (bonds D) A v) B ≤
      rSize A * dirichlet (bonds D) v / 2 + form J ω true B B := by
  let Z := source (bonds D) A v
  have hl := h.opt.first_moment h.bars h.swaps ha (neighborhood D)
    v B (fun x hx => ⟨hv x hx,hb x hx⟩)
  have hz : Zᴴ = Z := source_herm _ _ hs
  have he : (moment (rho D ω) (Bᴴ*Z)).re = (moment (rho D ω) (Z*B)).re := by
    simpa only [conjTranspose_mul,hz,Complex.conj_re] using
      congrArg Complex.re ((h.rep D).adj (Z*B))
  change 1 * ((moment (rho D ω) (Bᴴ*Z + Z*B)).re - _) ≤
    (moment (rho D ω) (excitation B (energy D J))).re at hl
  rw [one_mul,moment_add,Complex.add_re,he,(h.still D).excite hb] at hl
  change 2 * (moment (rho D ω) (Zᴴ*B)).re ≤ _ + (moment (rho D ω) (Bᴴ*delta (energy D J) B)).re
  rw [hz]
  linarith only [hl]

variable {ι : Type} [Fintype ι]

def costSide (J : ℝ) (ω : State) (A : Mat) (p : Packet ι) (V : Fields) :=
  (rSize A/8) • p.autocorr +
    drift (gram J ω true V V - (2:ℝ) • gram J ω false (p.apply (place A)) V)

def rebate (J : ℝ) (ω : State) (A : Mat) (p : Packet ι) (U V : Fields) :=
  gram J ω false (p.apply (place A)) U - gram J ω true V U

theorem Minimum.paired (h : Minimum J ω)
    (ha : ∀ i j, (A i j).im = 0) (hs : Aᴴ = A) (p : Packet ι)
    (hu : Known U) (hv : Known V) :
    Paired (costSide J ω A p V) (rebate J ω A p U V) (gram J ω true U U) := by
  intro F f t
  let P := p.apply (place A)
  have hp : Known P := p.known (place_known A)
  have hw := h.opt.1
  obtain ⟨D,hD,hU,hV,h1,h2,h3,h4,h5⟩ := ((eventually_ge_atTop (p.cover F)).and
    ((hu.core.probe_mem F f).and ((hv.quarter.core.probe_mem F f).and
      ((hu.form_probe hu hw J true F f f).and
      ((hv.quarter.form_probe hu hw J true F f f).and
      ((hv.quarter.form_probe hv.quarter hw J true F f f).and
      ((hp.quarter.form_probe hu hw J false F f f).and
        (hp.quarter.form_probe hv.quarter hw J false F f f)))))))).exists
  have hl := h.linear_response ha hs (mask (p.cover F) (p.wave F f t) D)
    (mask_zero hD _) (B:=probe F f U D + (t:ℂ) • probe F f (quarter V) D)
    (Submodule.add_mem _ hU (Submodule.smul_mem _ _ hV))
  rw [p.source_eq F D f t hD,p.cost_eq F D f t hD,form_scale,form_lin,h.square true t hU hV,
    h1,h2,h3,h4,h5,hv.lap_left hu hw,hv.lap_left hv.quarter hw,hv.lap_right hv h,
    hp.lap_left hu hw,hp.lap_left hv.quarter hw,hp.lap_right hv h] at hl
  unfold costSide rebate
  simp only [drift_add,drift_sub,drift_scale,kform_add,kform_sub,kform_scale]
  unfold P at hl
  linarith only [hl]

theorem Minimum.rebate_model (h : Minimum J ω) (A : Mat) (p : Packet ι)
    (hu : Known U) (hv : Known V) :
    ∃ S, Models (rebate J ω A p U V) S := by
  obtain ⟨T,hT⟩ := h.models (p.known (place_known A)) hu false
  obtain ⟨S,hS⟩ := h.models hv hu true
  exact ⟨_,hT.sub hS⟩

theorem Minimum.packet_window (h : Minimum J ω)
    (ha : ∀ i j, (A i j).im = 0) (hs : Aᴴ = A) (p : Packet ι)
    (hu : Known U) (hv : Known V) {C M N : Symbol}
    (hc : Series (gram J ω false (p.apply (place A)) V) C)
    (hm : Series (gram J ω true U U) M) (hn : Series (gram J ω true V V) N)
    {F : Domain} (hf : F.Nonempty) :
    let w := rebate J ω A p U V
    2 * (w 0 - Spectral.average F w) ≤
      green ((rSize A/8) • p.intensity + edgeWeight * (N - (2:ℝ) • C) + M) := by
  have ha' := (p.polynomial.scale (rSize A/8)).add (hn.sub (hc.scale 2)).drift
  obtain ⟨S,hS⟩ := h.rebate_model A p hu hv
  refine (h.paired ha hs p hu hv).window ha' hm ?_ hS hf
  have he : edgeWeight 1 = 0 := by simp [edgeWeight,gamma,cs_one]; norm_num
  rw [ContinuousMap.add_apply,ContinuousMap.mul_apply,he,zero_mul,add_zero,
    ContinuousMap.smul_apply,p.intensity_one,smul_eq_mul]
  unfold rSize
  positivity

end Nematic.Response
