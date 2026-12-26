module

public import Nematic.Density
public import Nematic.Bragg

/-!
# An invariant spatial mean with the square-window normalization
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.OrderMean

variable {U : Ultrafilter ℕ} {f g : Cell → ℂ} {a b : ℂ}

def HasAvg (U : Ultrafilter ℕ) (f : Cell → ℂ) (z : ℂ) :=
  Tendsto (fun L => sample L f) (U : Filter ℕ) (𝓝 z)

theorem HasAvg.unique (ha : HasAvg U f a) (hb : HasAvg U f b) : a = b :=
  tendsto_nhds_unique ha hb

theorem const (U : Ultrafilter ℕ) (a : ℂ) : HasAvg U (fun _ => a) a := by
  simp only [HasAvg,sample_const,tendsto_const_nhds]

theorem HasAvg.add (ha : HasAvg U f a) (hb : HasAvg U g b) :
    HasAvg U (fun x => f x + g x) (a+b) := by
  simp only [HasAvg,sample_add] at *
  exact ha.add hb

theorem HasAvg.scale (ha : HasAvg U f a) (c : ℝ) :
    HasAvg U (fun x => c • f x) (c • a) := by
  unfold HasAvg at *
  convert ha.const_smul c using 1
  funext L
  simp only [sample,block,Finset.smul_sum,smul_comm c (volume L)⁻¹]

theorem HasAvg.mul (ha : HasAvg U f a) (c : ℂ) :
    HasAvg U (fun x => c * f x) (c * a) := by
  unfold HasAvg at *
  convert ha.const_mul c using 1
  funext L
  simp only [sample,block,Finset.mul_sum,mul_smul_comm]

theorem sum {ι : Type} [Fintype ι] {F : ι → Cell → ℂ} {z : ι → ℂ}
    (h : ∀ i, HasAvg U (F i) (z i)) : HasAvg U (fun x => ∑ i, F i x) (∑ i, z i) := by
  unfold HasAvg
  convert tendsto_finsetSum Finset.univ (fun i _ => (h i : Tendsto _ _ _)) using 1
  funext L
  simp only [sample,block,Finset.smul_sum]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

theorem sample_re (L : ℕ) (f : Cell → ℂ) : (sample L f).re = sample L (fun x => (f x).re) := by
  simp [sample,block,Complex.re_sum]

theorem sample_im (L : ℕ) (f : Cell → ℂ) : (sample L f).im = sample L (fun x => (f x).im) := by
  simp [sample,block,Complex.im_sum]

theorem HasAvg.re (h : HasAvg U f a) :
    Tendsto (fun L => sample L (fun x => (f x).re)) U (𝓝 a.re) := by
  simp_rw [← sample_re]
  exact Complex.continuous_re.continuousAt.tendsto.comp h

theorem avg_spec (U : Ultrafilter ℕ) {c : ℝ} (hf : ∀ x, ‖f x‖ ≤ c) :
    HasAvg U f (avg U f) ∧ ‖avg U f‖ ≤ c := by
  let g := fun L => sample L f
  have hh : Metric.closedBall (0 : ℂ) c ∈ U.map g := by
    change ∀ᶠ L in U, g L ∈ Metric.closedBall (0 : ℂ) c
    exact Eventually.of_forall fun L => sample_mem (convex_closedBall _ _) L f
      (fun x => by simpa using hf x)
  obtain ⟨z,hz,he⟩ := (isCompact_closedBall (0 : ℂ) c).ultrafilter_le_nhds' _ hh
  have ht : Tendsto g U (𝓝 z) := he
  rw [avg,show limUnder _ _ = z from ht.limUnder_eq]
  exact ⟨ht,by simpa using hz⟩

theorem HasAvg.shift (h : HasAvg U f a) (hu : Expands U) {c : ℝ} (hb : ∀ x, ‖f x‖ ≤ c)
    (v : Cell) : HasAvg U (fun x => f (x+v)) a := by
  have ht (g : Cell → ℝ) (hg : ∀ x, ‖g x‖ ≤ c) := (sample_shift g hg v).mono_left hu
  have hr := ht (fun x => (f x).re) (fun x => (Complex.abs_re_le_norm _).trans (hb x))
  have hi := ht (fun x => (f x).im) (fun x => (Complex.abs_im_le_norm _).trans (hb x))
  have hz : Tendsto (fun L => sample L (fun x => f (x+v)) - sample L f) U (𝓝 0) := by
    have hh := (Complex.continuous_ofReal.continuousAt.tendsto.comp hr).add
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp hi).mul_const Complex.I)
    simp only [Complex.ofReal_zero,zero_mul,add_zero] at hh
    apply hh.congr
    intro L
    apply Complex.ext <;> simp [sample_re,sample_im]
  simpa [HasAvg] using hz.add (show Tendsto _ _ _ from h)

theorem finite_support (U : Ultrafilter ℕ) (hu : Expands U) (s : Finset Cell)
    (hf : ∀ x, x ∉ s → f x = 0) : HasAvg U f 0 := by
  let d := ∑ x ∈ s, ‖f x‖
  have ht : Tendsto (fun L => d / volume L) atTop (𝓝 0) := by
    simp_rw [volume_eq]
    exact tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
        (tendsto_atTop_add_const_right _ (3:ℝ) tendsto_natCast_atTop_atTop))
  apply (show Tendsto (fun L => sample L f) atTop (𝓝 0) from ?_).mono_left hu
  apply squeeze_zero_norm _ ht
  intro L
  have hb (i : Site L) :
      ‖block L (fun j => f (liftSite L j - liftSite L i))‖ ≤ d / volume L := by
    let e : Site L ↪ Cell := (liftSite L).trans (Equiv.subRight (liftSite L i)).toEmbedding
    have hle : ∑ j, ‖f (e j)‖ ≤ d := by
      have he : ∑ j, ‖f (e j)‖ = ∑ x ∈ Finset.univ.map e, ‖f x‖ := (Finset.sum_map Finset.univ e (fun x => ‖f x‖)).symm
      rw [he]
      have he' : ∑ x ∈ Finset.univ.map e, ‖f x‖ = ∑ x ∈ Finset.univ.map e ∩ s, ‖f x‖ :=
        (Finset.sum_subset (Finset.inter_subset_left) (fun x hx h => by
          rw [hf x (fun hs => h (Finset.mem_inter.mpr ⟨hx,hs⟩)),norm_zero])).symm
      rw [he']
      exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        (fun x _ _ => norm_nonneg _)
    apply (norm_sum_le _ _).trans
    simp only [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (volume_pos L)),
      ← Finset.mul_sum,div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (volume_pos L).le)
  apply (norm_sum_le _ _).trans
  conv_rhs => rw [← block_const L (d / volume L)]
  apply Finset.sum_le_sum
  intro i _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (volume_pos L))]
  exact mul_le_mul_of_nonneg_left (hb i) (inv_nonneg.mpr (volume_pos L).le)

theorem HasAvg.congr (h : HasAvg U f a) (hu : Expands U) (s : Finset Cell)
    (he : ∀ x, x ∉ s → f x = g x) : HasAvg U g a := by
  have ht := finite_support (f:=fun x => g x - f x) U hu s (fun x hx => by rw [he x hx,sub_self])
  simpa using ht.add h

theorem HasAvg.nonneg (h : HasAvg U f a) (hu : Expands U) (s : Finset Cell)
    (hp : ∀ x, x ∉ s → 0 ≤ (f x).re) : 0 ≤ a.re := by
  have ht := h.congr (g:=fun x => if x ∈ s then 0 else f x) hu s
    (fun x hx => (ite_eq_right hx).symm)
  apply ge_of_tendsto ht.re
  refine Eventually.of_forall fun L => ?_
  rw [← sample_const L (0:ℝ)]
  exact sample_le L fun x => by split <;> simp_all

end Nematic.OrderMean
