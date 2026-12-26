module

public import Nematic.MirrorFamily

/-!
# Vanishing overlap survives each active crossing in the limit
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.RP

open Matrix
open scoped ComplexOrder MatrixOrder

variable {I : ℕ → Type} [∀ n, Fintype (I n)] {R : Type}
  {G : ∀ n, Generator (I n) R} {A B X Y : Family I}

def Energy (G : ∀ n, Generator (I n) R) (X : Family I) :=
  Limited (fun n => (G n).q (X n) (X n))
def Low (G : ∀ n, Generator (I n) R) (X : Family I) :=
  Vanishes (fun n => (G n).q (X n) (X n))
def Crossing (G : ∀ n, Generator (I n) R) (A : Family I) :=
  ∃ b : ℝ, 0 < b ∧ ∀ᶠ n in atTop, ∃ i ∈ (G n).S, b ≤ (G n).w i ∧ (G n).C i = A n

theorem Low.limited (h : Low G X) : Energy G X := Vanishes.limited h

theorem Low.pair (h : Low G X) (hg : ∀ n, (G n).Good) (k : Energy G Y) :
    Vanishes (fun n => (G n).q (X n) (Y n)) :=
  cross_zero (b:=fun n => (G n).q) (fun n => (hg n).pos) h k

theorem Energy.adj (h : Energy G X) : Energy G (star X) := by
  change Limited (fun n => (G n).q (X n)ᴴ (X n)ᴴ)
  simp only [Generator.q_adj]
  exact h

theorem Energy.add (h : Energy G X) (hg : ∀ n, (G n).Good) (k : Energy G Y) : Energy G (X+Y) :=
  add_bound (b:=fun n => (G n).q) (fun n => (hg n).pos) h k

theorem Energy.scale (h : Energy G X) (hg : ∀ n, (G n).Good) (t : ℝ) : Energy G (t • X) :=
  scale_bound (b:=fun n => (G n).q) (fun n => (hg n).pos) t h

theorem transport (hu : Bounded A) (hb : Light X) (hc : Light Y)
    (hx : ∀ n, (X n).PosSemidef) (hy : ∀ n, (Y n).PosSemidef)
    (he : Vanishes (fun n => hs (X n) (Y n))) {t : ℝ} (ht : 0 < t) :
    ∃ P Q : Family I, (∀ n, (P n).PosSemidef ∧ (Q n).PosSemidef ∧ P n*Q n=0 ∧
      P n-Q n=X n-t • Y n) ∧
      Vanishes (fun n => t * hs (sandwich (A n) (Y n) (A n)) (X n) -
        hs (sandwich (A n) (Q n) (A n)) (P n)) := by
  choose P Q hp hq ho hsub hd hr using fun n => split_scaled (hx n) (hy n) ht.le
  have hf : Fades (X-P) := (he.mul t).squeeze (fun n => hs_pos.nn _) (Eventually.of_forall hr)
  have hQ : Light Q := by
    have hh : Q = t • Y + (-1:ℝ) • (X-P) := by
      ext n : 1
      simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,neg_one_smul,neg_sub,hd n]
      abel
    rw [hh]
    exact (hc.scale t).add (hf.light.scale _)
  refine ⟨P,Q,fun n => ⟨hp n,hq n,ho n,hsub n⟩,?_⟩
  have h1 := (hu.sand hf).pair hb
  have h2 := hf.pair (hu.right (hu.left hQ))
  apply (h1.add h2).congr
  filter_upwards with n
  have hh := transport_error (X n) (t • Y n) (P n) (Q n) (A n) (hd n)
  rw [hs_pos.sym (sandwich (A n) (Q n) _) (X n-P n)] at hh
  simp only [sandwich,mul_smul_comm,smul_mul_assoc,hs_pos.scale] at hh
  exact hh.symm

theorem cross_vanish (hg : ∀ n, (G n).Good) (hx : ∀ n, (X n).PosSemidef)
    (hy : ∀ n, (Y n).PosSemidef) (hb : Light X) (hc : Light Y)
    (hl : Low G X) (hk : Energy G Y) (ha : Crossing G A) (hu : Bounded A)
    (he : Vanishes (fun n => hs (X n) (Y n))) :
    Vanishes (fun n => hs (sandwich (A n) (Y n) (A n)) (X n)) := by
  obtain ⟨b,hb',ha⟩ := ha
  obtain ⟨d,hd,hk⟩ := hk
  refine vanishes_of_lt (fun n => hs_pos_pair ((hy n).mul_mul_conjTranspose_same _) (hx n)) ?_
  intro ε hε
  let t := b * ε / (4*(d+1))
  have ht : 0 < t := by unfold t; positivity
  have hsmall : 4*t*d < b*ε := by
    have hh : (4*(d+1))*t = b*ε := mul_div_cancel₀ _ (by positivity)
    nlinarith only [hh,ht]
  obtain ⟨P,Q,hpq,hh⟩ := transport hu hb hc hx hy he ht
  have hz := (hh.mul (2*b)).add (Vanishes.mul hl 2)
  filter_upwards [hz.small (by positivity : 0 < b*t*ε),ha,hk] with n hn hn' hd'
  obtain ⟨i,hi,hw,hi'⟩ := hn'
  obtain ⟨hp,hq,ho,hsub⟩ := hpq n
  have hpq' := (hg n).orthogonal hq hp (by
    have h := congrArg conjTranspose ho
    rwa [conjTranspose_mul,hp.isHermitian.eq,hq.isHermitian.eq,conjTranspose_zero] at h) hi
  have hg' := (hg n).pos
  rw [hi',← neg_sub (P n),hg'.neg,hg'.sym _ (-_),hg'.neg,neg_neg,hsub] at hpq'
  have hlim := hpq'.trans (hg'.diff_le _ _)
  rw [hg'.scale,hg'.scale'] at hlim
  have hnn := hs_pos_pair ((hq.mul_mul_conjTranspose_same (A n))) hp
  change 0 ≤ hs (sandwich (A n) (Q n) (A n)) (P n) at hnn
  have hle := mul_le_mul_of_nonneg_right hw hnn
  have hsmall' := mul_lt_mul_of_pos_right hsmall ht
  apply (mul_lt_mul_iff_right₀ (show 0 < 2*b*t by positivity)).mp
  linarith only [hn,hle,hlim,hsmall',show 0 < b*t*ε by positivity,mul_le_mul_of_nonneg_left hd' (sq_nonneg t)]

end Nematic.RP
