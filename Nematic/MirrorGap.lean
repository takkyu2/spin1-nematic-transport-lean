module

public import Nematic.MirrorForm

/-!
# A positive energy form with reflection-positive couplings
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.RP

open Matrix
open scoped ComplexOrder MatrixOrder


structure Generator (I R : Type) where
  a : ℝ
  H : M I
  w : R → ℝ
  C : R → M I
  S : Finset R

namespace Generator

variable {I R : Type} [Fintype I] (g : Generator I R)

def q (X Y : M I) :=
  g.a * hs X Y - hs (g.H * X) Y - hs (X * g.Hᴴ) Y -
    ∑ i ∈ g.S, g.w i * hs (sandwich (g.C i) X (g.C i)) Y

structure Good : Prop where
  herm : g.Hᴴ = g.H
  ch : ∀ i ∈ g.S, (g.C i)ᴴ = g.C i ∨ (g.C i)ᴴ = -g.C i
  weights : ∀ i ∈ g.S, 0 ≤ g.w i
  nn : ∀ X, 0 ≤ g.q X X

theorem q_add (X Y Z : M I) : g.q (X+Y) Z = g.q X Z + g.q Y Z := by
  simp only [q,sandwich,mul_add,add_mul,hs_pos.add,Finset.sum_add_distrib]
  ring

theorem q_smul (t : ℝ) (X Y : M I) : g.q (t • X) Y = t * g.q X Y := by
  simp only [q,sandwich,mul_smul_comm,smul_mul_assoc,hs_pos.scale,Finset.mul_sum,mul_sub]
  simp only [mul_left_comm t]

variable {g}

theorem Good.pos (h : g.Good) : Positive g.q where
  nn := h.nn
  add := g.q_add
  scale := g.q_smul
  sym X Y := by
    have he (i) (hi : i ∈ g.S) :
        hs (sandwich (g.C i) X (g.C i)) Y = hs (sandwich (g.C i) Y (g.C i)) X := by
      rw [hs_sandwich,hs_pos.sym]
      rcases h.ch i hi with ha | ha <;> simp [ha,sandwich]
    unfold q
    rw [hs_pos.sym X Y,hs_left,hs_right,conjTranspose_conjTranspose,h.herm,
      hs_pos.sym X (g.H*Y),hs_pos.sym X (Y*g.H)]
    congr 1
    exact Finset.sum_congr rfl fun i hi => congrArg _ (he i hi)

theorem q_adj (g : Generator I R) (X Y : M I) : g.q Xᴴ Yᴴ = g.q X Y := by
  have hh (A : M I) : sandwich A Xᴴ A = (sandwich A X A)ᴴ := by
    simp [sandwich,Matrix.mul_assoc]
  unfold q
  simp only [hh,hs_adj]
  rw [show g.H * Xᴴ = (X * g.Hᴴ)ᴴ by simp,show Xᴴ * g.Hᴴ = (g.H * X)ᴴ by simp,hs_adj,hs_adj]
  ring

/-- Orthogonal positive matrices pay for every individual cross interaction. -/
theorem Good.orthogonal (h : g.Good) {X Y : M I} (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (ho : X * Y = 0) {i : R} (hi : i ∈ g.S) :
    2 * g.w i * hs (sandwich (g.C i) X (g.C i)) Y ≤ g.q (X-Y) (X-Y) := by
  have ha : hs X Y = 0 := by simp [hs,hy.isHermitian.eq,ho]
  have hb : hs (g.H * X) Y = 0 := by simp [hs,hy.isHermitian.eq,Matrix.mul_assoc,ho]
  have hc : hs (X * g.Hᴴ) Y = 0 := by
    have hyx := congrArg conjTranspose ho
    rw [conjTranspose_mul,hy.isHermitian.eq,hx.isHermitian.eq,conjTranspose_zero] at hyx
    simp [hs,hy.isHermitian.eq,trace_mul_cycle X g.Hᴴ Y,hyx]
  have hd (j) (hj : j ∈ g.S) :
      0 ≤ g.w j * hs (sandwich (g.C j) X (g.C j)) Y :=
    mul_nonneg (h.weights _ hj) (hs_pos_pair (hx.mul_mul_conjTranspose_same _) hy)
  have he := Finset.single_le_sum hd hi
  have hf : g.q X Y = -(∑ j ∈ g.S, g.w j * hs (sandwich (g.C j) X (g.C j)) Y) := by
    simp only [q,ha,hb,hc,mul_zero,sub_zero,zero_sub]
  rw [h.pos.diff,hf]
  linarith only [he,h.nn X,h.nn Y]

end Generator

end Nematic.RP
