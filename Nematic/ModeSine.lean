module

public import Nematic.ModeWave

/-!
# Small sine transforms for distant commuting probes
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Velocity

open NormedSpace
open scoped Matrix.Norms.L2Operator

open Response Patch Matrix


variable {ω : State} {D : Domain} {x y : Cell} {r : ℕ} {A : Mat} {J t T : ℝ}

theorem interior_local (hx : x ∈ D) (A : Mat) :
    localOp D x A ∈ Response.interior (core D) := by
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  rw [← one_lab]
  exact lab_mem (by simpa [sites])

theorem imag (ht : 0 ≤ 1+2*J) (hu : 0 ≤ -J) (hl : Local ω)
    (b : BasisOn J ω D) (ha : Aᴴ=A) (hn : scale A ≤ 2)
    (hf : region (box x r) ⊆ D) (hy : y ∈ D) (hd : r+1 < dist x y)
    (htm : 0 ≤ t) (htT : t ≤ T) :
    |(wave b.a b.E (localOp D y A) (localOp D x A) t).im| ≤ 2 * toll r T * t := by
  have hi := origin_mem x r
  have hr : Rep (rho D ω) := hl.rep _
  have hh := transported b.good hr (show rho D ω [] = 1 from hl.unit)
    (interior_local hy A) htm (K:=band D J (links (box x r)))
    (A:=localOp D x A) (evolve_mem hi hf J A) (c:=toll r T)
    (fun _ hs => truncation ht hu hn hf hs.1 (hs.2.trans htT))
  let Z := evolve D J (box x r) x A t
  have hc : Commute Z (localOp D y A) :=
    supported hi D J A t (fun he => hd.not_ge (mem_box.mp (collar x r he))) A
  have hz : Zᴴ = Z := flow_adj (band_adj (links_mono ((sub _).trans hf)) J)
    (show IsSelfAdjoint (localOp D x A) from local_adj _ _ ha) t
  have he : (moment (rho D ω) ((localOp D y A)ᴴ * Z)).im = 0 := by
    rw [← Complex.conj_eq_iff_im,← hr.adj,conjTranspose_mul,conjTranspose_conjTranspose,hz,
      local_adj _ _ ha,hc.eq]
  have hm := (Complex.abs_im_le_norm _).trans hh
  change |(moment (rho D ω) ((localOp D y A)ᴴ * Z) - _).im| ≤ _ at hm
  rw [Complex.sub_im,he,zero_sub,abs_neg] at hm
  have hp : 0 ≤ toll r T := by unfold toll; positivity
  exact hm.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((local_norm D y A).trans hn) hp) htm)

def channel (b : BasisOn J ω D) (A : Mat) (x : Cell) := b.a (localOp D x A)
def product (b : BasisOn J ω D) (A : Mat) (x y : Cell) (i : Fin b.n) :=
  (conj (channel b A x i) * channel b A y i).re

theorem sine (ht : 0 ≤ 1+2*J) (hu : 0 ≤ -J) (hl : Local ω)
    (b : BasisOn J ω D) (ha : Aᴴ=A) (hn : scale A ≤ 2)
    (hf : region (box x r) ⊆ D) (hg : region (box y r) ⊆ D)
    (hd : r+1 < dist x y) (htm : 0 ≤ t) (htT : t ≤ T) :
    |∑ i, Real.sin (t*b.E i) * product b A x y i| ≤ 2*toll r T*t := by
  have hx := hf (sub _ (origin_mem x r))
  have hy := hg (sub _ (origin_mem y r))
  have h1 := imag ht hu hl b ha hn hf hy hd htm htT
  have h2 := imag ht hu hl b ha hn hg hx (show r+1 < dist y x by
    unfold dist at hd ⊢; omega) htm htT
  have he (p q : ℂ) (e : ℝ) :
      (conj p * (phase t e * q)).im + (conj q * (phase t e * p)).im =
        2 * (Real.sin (t*e) * (conj p*q).re) := by
    simp [-Complex.ofReal_mul,phase,Complex.exp_mul_I,Complex.mul_im,Complex.mul_re,← Complex.ofReal_sin,
      ← Complex.ofReal_cos]
    ring
  have hh := abs_add_le _ _ |>.trans (add_le_add h2 h1)
  simp only [wave,Complex.im_sum,← Finset.sum_add_distrib,he,← Finset.mul_sum,abs_mul,
    abs_of_pos (zero_lt_two : (0:ℝ)<2)] at hh
  unfold product channel
  linarith

end Nematic.Velocity
