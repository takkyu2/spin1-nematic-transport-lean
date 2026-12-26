module

public import Nematic.GramAtom

/-!
# Removing the zero frequency in translated source estimates
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Response

open Matrix
open scoped InnerProductSpace

open Patch Spectral

open OrderMean (Expands)
variable {J : ℝ} {ω : State} {U V : Fields} {A : Mat}
  {u : Ultrafilter ℕ} {C M N : Symbol} {ι : Type} [Fintype ι]

theorem Minimum.avg_cost (h : Minimum J ω) (s : Bool) (hu : Known U) (hv : Known V)
    (L : ℕ) :
    ‖sample L (gram J ω s U V)‖ ≤
      (sample L (gram J ω s V V) + sample L (gram J ω s U U)) / 2 := by
  let F := Nematic.square L
  let f := fun _ : Cell => (1:ℝ)
  have hw := h.opt.1
  obtain ⟨D,h1,h2,h3,h4,h5⟩ := ((hu.form_probe hv hw J s F f f).and
    ((hv.form_probe hv hw J s F f f).and ((hu.form_probe hu hw J s F f f).and
    ((hv.core.probe_mem F f).and (hu.core.probe_mem F f))))).exists
  have ht := h.cross_cost s h4 h5
  rw [h1,h2,h3] at ht
  have ha (w : Cov) : sample L w = ((F.card:ℝ)^2)⁻¹ * kernelForm F w f f := by
    simp only [← square_sample,Spectral.average,kernelForm,f,one_mul,F]
  rw [ha,ha,ha,norm_mul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ ((F.card:ℝ)^2)⁻¹),
    ← mul_add,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ht (by positivity)

theorem Minimum.clear (h : Minimum J ω) (he : Expands u) (s : Bool) (hu : Known U) (hv : Known V)
    (hm : Series (gram J ω s U U) M) (hn : Series (gram J ω s V V) N) :
    AtZero u (gram J ω s U V) 0 := by
  have hp := series_zero he hm
  have hq := series_zero he hn
  unfold AtZero at *
  refine squeeze_zero_norm (h.avg_cost s hu hv) ?_
  simpa using (hq.add hp).div_const 2

theorem Known.packet_gram (h : Known U) (g : Known V) (hw : TI ω)
    (J : ℝ) (s : Bool) (p : Packet ι) :
    gram J ω s (p.apply U) V =
      ∑ i, p.coeff i • fun x => gram J ω s U V (x+p.site i) := by
  ext x
  obtain ⟨D,h1,h2⟩ := (((p.known h).view g hw J s x 0).and
    (eventually_all.mpr fun i => h.view g hw J s (x+p.site i) 0)).exists
  simp only [sub_zero] at h1 h2
  rw [← h1,Finset.sum_apply]
  simp only [Pi.smul_apply,smul_eq_mul,← h2,Packet.apply,form,conjTranspose_sum,Finset.sum_mul,
    moment_sum,Complex.re_sum,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    Matrix.smul_mul,moment_smul,Complex.re_ofReal_mul]

theorem Minimum.packet_atom (h : Minimum J ω) (he : Expands u) (s : Bool)
    (p : Packet ι) (hu : Known U) (hv : Known V) :
    AtZero u (gram J ω s (p.apply U) V)
      ((∑ i, p.coeff i) * zeroPart u (gram J ω s U V)) := by
  rw [hu.packet_gram hv h.opt.1,Finset.sum_mul]
  exact atZero_sum _ fun i _ =>
    ((h.zero s hu hv u).shift he (h.cost s hu hv) (p.site i)).scale _

theorem Minimum.charge (h : Minimum J ω) (he : Expands u)
    (ha : ∀ i j, (A i j).im = 0) (hs : Aᴴ = A) (p : Packet ι)
    (hu : Known U) (hv : Known V)
    (hc : Series (gram J ω false (p.apply (place A)) V) C)
    (hm : Series (gram J ω true U U) M) (hn : Series (gram J ω true V V) N) :
    2 * (rebate J ω A p U V 0 -
      (∑ i, p.coeff i) * zeroPart u (gram J ω false (place A) U)) ≤
      green ((rSize A/8) • p.intensity + edgeWeight * (N - (2:ℝ) • C) + M) := by
  have ht := (h.packet_atom he false p (place_known A) hu).sub (h.clear he true hv hu hn hm)
  rw [sub_zero] at ht
  unfold AtZero at ht
  apply le_of_tendsto' ((ht.const_sub (rebate J ω A p U V 0)).const_mul 2)
  intro L
  simpa only [square_sample,rebate] using h.packet_window ha hs p hu hv hc hm hn (square_nonempty L)

end Nematic.Response
