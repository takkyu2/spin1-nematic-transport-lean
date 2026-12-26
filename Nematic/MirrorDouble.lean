module

public import Nematic.MirrorBlocks

/-!
# Amplifying a two-sided energy form and comparing a wave with its positive parts
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.RP

open Matrix
open scoped ComplexOrder MatrixOrder


open Mirror
variable {I R : Type} [Fintype I]

namespace Generator

def twice (g : Generator I R) : Generator (Twice I) R where
  a := g.a
  H := twin g.H
  w := g.w
  C i := twin (g.C i)
  S := g.S

theorem four (g : Generator I R) (X Y Z W : M I) :
    g.twice.q (fromBlocks X Y Z W) (fromBlocks X Y Z W) =
      g.q X X + g.q Y Y + g.q Z Z + g.q W W := by
  simp only [q,twice,twin,diag2,hs,sandwich,fromBlocks_multiply,fromBlocks_conjTranspose,
    conjTranspose_zero,Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add,trace_blocks,
    trace_add,Complex.add_re,mul_add,Finset.sum_add_distrib]
  ring

theorem Good.twice {g : Generator I R} (h : g.Good) : g.twice.Good where
  herm := (twin_adj _).trans (congrArg twin h.herm)
  ch i hi := by
    change (twin (g.C i))ᴴ = twin (g.C i) ∨ (twin (g.C i))ᴴ = -twin (g.C i)
    rcases h.ch _ hi with ha|ha <;> simp only [twin_adj,ha,twin_neg,true_or,or_true]
  weights := h.weights
  nn X := by
    have he : X = fromBlocks X.toBlocks₁₁ X.toBlocks₁₂ X.toBlocks₂₁ X.toBlocks₂₂ := by
      ext i j : 1; cases i <;> cases j <;> rfl
    rw [he,four]
    exact add_nonneg (add_nonneg (add_nonneg (h.nn _) (h.nn _)) (h.nn _)) (h.nn _)

theorem reflect_le {g : Generator I R} (h : g.Good) (X : M I) :
    g.q (left X) (left X) + g.q (right X) (right X) ≤ 2 * g.q X X := by
  have hh (A : M I) : hs (A * left X) (left X) = hs (A*X) X := by
    simp only [hs,left_adj,Matrix.mul_assoc,left_sq]
  have hk (A : M I) : hs (right X * Aᴴ) (right X) = hs (X * Aᴴ) X := by
    rw [hs,hs,right_adj,trace_mul_cycle (right X),trace_mul_cycle X,
      right_sq]
  have hed (Z A : M I) (hz : Zᴴ = Z) : hs (Z * Aᴴ) Z = hs (A*Z) Z := by
    rw [← hs_adj (Z*Aᴴ) Z,conjTranspose_mul,conjTranspose_conjTranspose,hz]
  have hem := Finset.sum_le_sum (s:=g.S) fun i hi => mul_le_mul_of_nonneg_left
    (reflection X (g.C i) (g.C i)) (h.weights _ hi)
  change (∑ i ∈ g.S, g.w i * (2 * gram X (g.C i) (g.C i))) ≤
    ∑ i ∈ g.S, g.w i * (gram (left X) (g.C i) (g.C i) +
    gram (right X) (g.C i) (g.C i)) at hem
  have h0 : hs (left X) (left X) = hs X X := by simpa using hh 1
  have h1 : hs (right X) (right X) = hs X X := by simpa using hk 1
  unfold q
  rw [h0,h1,hed _ _ (left_adj X),hh,← hed _ _ (right_adj X),hk]
  simp only [gram,mul_add,Finset.sum_add_distrib,mul_left_comm _ (2:ℝ),
    ← Finset.mul_sum] at hem
  linarith only [hem]

theorem amplify_le {g : Generator I R} (h : g.Good) (X : M I) :
    g.twice.q (hat X) (hat X) ≤ 4 * g.q X X := by
  rw [hat,four,q_adj]
  linarith only [reflect_le h X]

end Generator

end Nematic.RP
