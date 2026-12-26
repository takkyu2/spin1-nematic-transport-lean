module

public import Nematic.Majorant
public import Nematic.Separated

/-!
# Pairing adjacent sites on the far line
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

open OrderMean

theorem adjacent_sum (L : ℕ) (hL : Even L) (f : ℕ → ℝ) {c : ℝ}
    (hf : ∀ j, j+1 < L → c ≤ f j + f (j+1)) :
    L*c ≤ 2 * ∑ j ∈ Finset.range L, f j := by
  obtain ⟨k,rfl⟩ := hL
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show k+1+(k+1) = k+k+1+1 by omega,Finset.sum_range_succ,Finset.sum_range_succ]
    have he := ih fun j hj => hf j (by omega)
    rw [Nat.cast_succ,Nat.cast_succ]
    linarith only [he,hf (k+k) (by omega)]

def x0 (i : ℕ) : Cell := (i,0)
def x1 (L j : ℕ) : Cell := ((j:ℤ) + 3*L,0)

theorem pairs_formula (L : ℕ) (g : Cell → Cell → ℝ) :
    pairs L g = ∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L, g (x0 i) (x1 L j) := by
  simp only [pairs,shift_sum,line_sum,add_zero,x0,x1,offset,Prod.mk_add_mk]


theorem paired_lower (hm : Minimizes J 1 ω) (hj : Interior J 1) (ht : 0 ≤ 1+2*J)
    {R : RMat} (hr : Frame R) {L : ℕ} (hL : Even L) (hd : 4*L ≤ r) (z : ℤ) :
    (L:ℝ)^2 * |RP.D ω ((r:ℤ),z)| ≤ 2 * pairs L (tripleSum (turn R ω)) := by
  let q := |RP.D ω ((r:ℤ),z)|
  let g := tripleSum (turn R ω)
  have hl (i : ℕ) (hi : i ∈ Finset.range L) :
      L*q ≤ 2*∑ j ∈ Finset.range L, g (x0 i) (x1 L j) := by
    apply adjacent_sum L hL
    intro j hj'
    have h (m : ℕ) (hk : m < L) :
        0 ≤ g (x0 i) (x1 L m) ∧ (Odd (m+3*L-i) → q ≤ g (x0 i) (x1 L m)) := by
      have hi' := Finset.mem_range.mp hi
      have hx : x0 i ≠ x1 L m := by simp [x0,x1];omega
      have he := majorant hm hj hr hx
      refine ⟨(abs_nonneg _).trans he,fun ho => ?_⟩
      apply le_trans _ he
      rw [show x1 L m-x0 i = (((m+3*L-i:ℕ):ℤ),0) by ext <;> simp [x0,x1]; omega]
      have hmin : Minimizes (- -J) 1 ω := by simpa using hm
      exact (RP.shorter (by linarith : 0 ≤ 1-2*(-J)) hj.1.le hmin z ho (by omega)).trans
        (le_abs_self _)
    have ha := h j (by omega)
    have hb := h (j+1) hj'
    by_cases hodd : Odd (j+3*L-i)
    · exact (ha.2 hodd).trans (le_add_of_nonneg_right hb.1)
    have ho : Odd (j+1+3*L-i) := by
      rw [Nat.odd_iff] at hodd ⊢
      have hi' := Finset.mem_range.mp hi
      omega
    exact (hb.2 ho).trans (le_add_of_nonneg_left ha.1)
  have he := Finset.sum_le_sum hl
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_range,← Finset.mul_sum,← mul_assoc,← sq] at he
  rw [pairs_formula]
  exact he

theorem paired_upper (hw : ω ∈ (face J 1).extremePoints ℝ) (ht : 0 ≤ 1+2*J)
    (hu : 0 ≤ -J) {R : RMat} (hr : Frame R)
    (h0 : ∀ a b, a ≠ b → turn R ω [(0,a,b)] = 0) (hk : 4 ≤ k) :
    pairs (32*k) (tripleSum (turn R ω)) ≤ 534*(32*k:ℕ) := by
  have h {a b : C} (hab : a ≠ b) :=
    pairs_le (min_turn hw.1 hr) ht hu (cross_probe hab) (cross_clear hr h0 hw hab) hk
  have he (L : ℕ) (η : State) : pairs L (tripleSum η) =
      pairs L (cov η (cross 0 1)) + pairs L (cov η (cross 0 2)) + pairs L (cov η (cross 1 2)) :=
    by simp only [pairs,tripleSum,Finset.sum_add_distrib]
  rw [he]
  linarith only [h (show (0:C) ≠ 1 by decide),h (show (0:C) ≠ 2 by decide),
    h (show (1:C) ≠ 2 by decide)]

end Nematic.Velocity
