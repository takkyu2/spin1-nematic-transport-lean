module

public import Nematic.PacketWindow
public import Nematic.OrderMean

/-!
# The spatial atom of any pair of local probes
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Response

open Matrix
open scoped InnerProductSpace

open Patch Spectral

open Finset
open OrderMean (Expands)
variable {J : ℝ} {ω : State} {D : Domain} {U V : Fields}
  {u : Ultrafilter ℕ} {w : Cov} {a : ℝ}

def AtZero (u : Ultrafilter ℕ) (w : Cov) (a : ℝ) :=
  Tendsto (fun L => sample L w) (u : Filter ℕ) (𝓝 a)

def zeroPart (u : Ultrafilter ℕ) (w : Cov) :=
  limUnder (u : Filter ℕ) (fun L => sample L w)

theorem AtZero.eq (h : AtZero u w a) : zeroPart u w = a :=
  Tendsto.limUnder_eq h

theorem AtZero.shift (h : AtZero u w a) (he : Expands u)
    {d : ℝ} (hw : ∀ z, ‖w z‖ ≤ d) (x : Cell) : AtZero u (fun y => w (y+x)) a := by
  have ht := (sample_shift w hw x).mono_left he
  simpa [AtZero] using ht.add (show Tendsto _ _ _ from h)

theorem AtZero.sub {v : Cov} {b : ℝ} (h : AtZero u w a) (g : AtZero u v b) :
    AtZero u (w-v) (a-b) := by
  simp only [AtZero,Pi.sub_def,sample_sub] at *
  exact h.sub g

theorem AtZero.scale (h : AtZero u w a) (t : ℝ) : AtZero u (t • w) (t*a) := by
  unfold AtZero at *
  convert h.const_mul t using 1
  funext L
  simp only [sample,block,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_left_comm t]

theorem atZero_sum {ι : Type} {f : ι → Cov} {c : ι → ℝ} (I : Finset ι)
    (h : ∀ i ∈ I, AtZero u (f i) (c i)) : AtZero u (∑ i ∈ I, f i) (∑ i ∈ I, c i) := by
  unfold AtZero at *
  convert tendsto_finsetSum I h using 1
  funext L
  simp only [sample,block,Finset.sum_apply,Finset.smul_sum]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem series_zero {S : Symbol} (he : Expands u) (hw : Series w S) : AtZero u w 0 := by
  induction hw with
  | single z =>
    have hh := OrderMean.finite_support (f:=fun x => (impulse z x:ℂ)) u he {z}
      (by intro x hx; simp_all [impulse])
    simpa only [AtZero,Complex.ofReal_re,Complex.zero_re] using hh.re
  | zero =>
    simpa only [AtZero,Pi.zero_def,sample_const] using
      (tendsto_const_nhds (x:=(0:ℝ)) (f:=(u : Filter ℕ)))
  | scale t _ h => simpa using h.scale t
  | add _ _ h g =>
    simp only [AtZero,Pi.add_def,sample_add] at *
    simpa only [add_zero] using h.add g

theorem square_sample (w : Cov) (L : ℕ) : Spectral.average (square L) w = sample L w := by
  simp only [Spectral.average,square_map,card_map,card_univ,sum_map,sample,block_formula,
    ← sum_div,volume]
  rw [sum_comm]
  ring

theorem sample_positive (hw : PositiveKernel w) (L : ℕ) : 0 ≤ sample L w := by
  have hh := hw (Site L) (liftSite L) (fun _ => 1)
  simp only [one_mul] at hh
  simp only [sample,block_formula,← sum_div]
  rw [sum_comm]
  exact div_nonneg (div_nonneg hh (volume_pos L).le) (volume_pos L).le

theorem Minimum.cross_cost (h : Minimum J ω) (s : Bool) {A B : Op (Space D)}
    (ha : A ∈ interior (core D)) (hb : B ∈ interior (core D)) :
    ‖form J ω s B A‖ ≤ (form J ω s A A + form J ω s B B) / 2 := by
  have ht (t : ℝ) := h.pos s (A:=A + (t:ℂ) • B)
    (Submodule.add_mem _ ha (Submodule.smul_mem _ _ hb))
  simp_rw [h.square s _ ha hb] at ht
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> linarith only [ht (-1),ht 1]

theorem Minimum.cost (h : Minimum J ω) (s : Bool) (hu : Known U) (hv : Known V) (z : Cell) :
    ‖gram J ω s U V z‖ ≤ (gram J ω s V V 0 + gram J ω s U U 0) / 2 := by
  have hw := h.opt.1
  obtain ⟨D,h1,h2,h3,h4,h5⟩ := ((hu.view hv hw J s z 0).and
    ((hv.view hv hw J s 0 0).and ((hu.view hu hw J s z z).and
    ((hv.core 0).and (hu.core z))))).exists
  simp only [sub_zero,sub_self] at h1 h2 h3
  rw [← h1,← h2,← h3]
  exact h.cross_cost s h4 h5

theorem spatial_atom (u : Ultrafilter ℕ) {d : ℝ} (hw : ∀ z, ‖w z‖ ≤ d) :
    AtZero u w (zeroPart u w) := by
  have h := (OrderMean.avg_spec (f:=fun z => (w z:ℂ)) (c:=d) u
    (fun z => by simpa using hw z)).1.re
  simp only [Complex.ofReal_re] at h
  rw [zeroPart,h.limUnder_eq]
  exact h

theorem Minimum.zero (h : Minimum J ω) (s : Bool) (hu : Known U) (hv : Known V)
    (u : Ultrafilter ℕ) :
    AtZero u (gram J ω s U V) (zeroPart u (gram J ω s U V)) :=
  spatial_atom u (h.cost s hu hv)

theorem Minimum.interval (h : Minimum J ω) (s : Bool) (hu : Known U) (u : Ultrafilter ℕ) :
    zeroPart u (gram J ω s U U) ∈ Set.Icc 0 (gram J ω s U U 0) := by
  have ht := h.zero s hu hu u
  refine ⟨ge_of_tendsto' ht (sample_positive (h.diag s hu)),le_of_tendsto' ht fun L => ?_⟩
  apply (sample_le L (g:=fun _ => gram J ω s U U 0) ?_).trans_eq (sample_const L _)
  intro z
  have hh := h.cost s hu hu z
  rw [Real.norm_eq_abs,abs_le] at hh
  linarith only [hh.2]

end Nematic.Response
