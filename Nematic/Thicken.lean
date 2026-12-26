module

public import Nematic.Rectangles

/-!
# Dual cost of widening a line segment
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Velocity

open NormedSpace
open scoped Matrix.Norms.L2Operator

open Response Patch Matrix

variable {D F G : Domain} {J : ℝ} {ω : State} {A : Mat} {n L k r : ℕ} {T : ℝ}

def ribbon (L k : ℕ) (z : Cell) := shift (rect L k) z ×ˢ ({true} : Finset Bool)

def jump (L j : ℕ) (z : Cell) (p : Cell → ℝ) :=
  ∑ i ∈ Finset.range L, (p (((i:ℤ),(0:ℤ)) + z) - p (((i:ℤ),(j:ℤ)) + z))

theorem telescope (L j : ℕ) (z : Cell) (p : Cell → ℝ) :
    jump L j z p = ∑ e ∈ ribbon L j z, (p e.1 - p (tip e)) := by
  rw [ribbon,Finset.sum_product,shift_sum,rect_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Finset.sum_singleton,tip]
  convert (Finset.sum_range_sub' (fun n : ℕ => p (((i:ℤ),(n:ℤ))+z)) j).symm using 1
  apply Finset.sum_congr rfl
  intro a _
  rw [show ((i:ℤ),(a:ℤ)) + z + step true = (((i:ℤ),((a+1:ℕ):ℤ))+z) by
    rw [add_right_comm];simp [step,Prod.mk_add_mk]]

theorem jump_le (L : ℕ) {j : ℕ} (hj : j ≤ k) (z : Cell) (p : Cell → ℝ) :
    jump L j z p ^ 2 ≤ (L:ℝ) * k * Grad (ribbon L k z) p := by
  rw [telescope]
  apply (sum_square ..).trans
  have hs : ribbon L j z ⊆ ribbon L k z := by
    intro e he
    simp only [ribbon,Finset.mem_product,mem_shift,rect_mem] at he ⊢
    exact ⟨⟨he.1.1,he.1.2.1,he.1.2.2.1,by omega⟩,he.2⟩
  apply mul_le_mul _ (Finset.sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _ => sq_nonneg _)) (by positivity) (by positivity)
  apply le_trans (Nat.cast_le.mpr (Finset.card_le_card hs))
  simp [ribbon,shift_card,rect_card]

def sheet (b : BasisOn J ω D) (A : Mat) (L k : ℕ) (z : Cell) :=
  (k:ℝ)⁻¹ • field b A (shift (rect L k) z)

def strip (b : BasisOn J ω D) (A : Mat) (L : ℕ) (z : Cell) := field b A (shift (line L) z)

theorem dot_sheet (b : BasisOn J ω D) (A : Mat) (L : ℕ) (hk : 0 < k) (z : Cell)
    (f : Fin b.n → ℂ) :
    (k:ℝ) * dot (strip b A L z - sheet b A L k z) f =
      ∑ j ∈ Finset.range k, jump L j z (profile b A f) := by
  have he : dot (sheet b A L k z) f = (k:ℝ)⁻¹ * dot (field b A (shift (rect L k) z)) f :=
    map_smul (realDot f) _ _
  rw [dot_diff,he,mul_sub,mul_inv_cancel_left₀ (by positivity),strip,window_dot,window_dot,
    shift_sum,line_sum,shift_sum,rect_sum]
  simp only [jump,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  rw [Finset.sum_comm (s:=Finset.range L) (t:=Finset.range k)]

theorem dot_sheet_sq (b : BasisOn J ω D) (A : Mat) (L : ℕ) (hk : 0 < k) (z : Cell)
    (f : Fin b.n → ℂ) :
    dot (strip b A L z - sheet b A L k z) f ^ 2 ≤
      (L:ℝ) * k * Grad (ribbon L k z) (profile b A f) := by
  apply le_of_mul_le_mul_left _ (show 0 < (k:ℝ)^2 by positivity)
  rw [← mul_pow,dot_sheet b A L hk]
  apply (sum_square ..).trans
  have hh := Finset.sum_le_sum (s:=Finset.range k)
    fun _ hj => jump_le L (Finset.mem_range.mp hj).le z (profile b A f)
  apply (mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ (Finset.range k).card)).trans_eq
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  ring

end Nematic.Velocity
