module

public import Nematic.Rectangles

/-!
# Weighted channel estimates for the finite low pass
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

variable (b : BasisOn J ω D)

def tally (T : ℝ) (v : Fin b.n → ℂ) := ∑ i, |low b T i| * ‖v i‖^2

def retained (T : ℝ) (v w : Fin b.n → ℂ) := ∑ i, low b T i * (conj (v i) * w i).re

def weighted (T : ℝ) (v : Fin b.n → ℂ) : Fin b.n → ℂ := fun i => |low b T i| * v i

theorem retained_le (T : ℝ) (v w : Fin b.n → ℂ) :
    2*retained b T v w ≤ tally b T v + tally b T w := by
  rw [retained,Finset.mul_sum,tally,tally,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h : low b T i * (conj (v i) * w i).re ≤ |low b T i| * (‖v i‖*‖w i‖) := by
    apply (le_abs_self _).trans
    rw [abs_mul,← norm_star (v i),← norm_mul]
    exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg _)
  nlinarith only [h,mul_nonneg (abs_nonneg (low b T i)) (sq_nonneg (‖v i‖-‖w i‖))]

theorem tally_nn (T : ℝ) (v : Fin b.n → ℂ) : 0 ≤ tally b T v :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem tally_le (hT : 0 ≤ T) (v : Fin b.n → ℂ) : tally b T v ≤ 3 * mass2 v := by
  rw [mass2,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (low_bounds b hT i).1 (sq_nonneg _)

theorem tally_split (T : ℝ) (v w : Fin b.n → ℂ) :
    tally b T v ≤ 3*tally b T (v-w) + 3/2*tally b T w := by
  simp only [tally,Finset.mul_sum,← Finset.sum_add_distrib,Pi.sub_apply]
  refine Finset.sum_le_sum fun i _ => ?_
  have he : ‖v i‖ ≤ ‖v i-w i‖ + ‖w i‖ := by simpa using norm_add_le (v i-w i) (w i)
  have h : ‖v i‖^2 ≤ 3*‖v i-w i‖^2 + 3/2*‖w i‖^2 := by
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) he 2,sq_nonneg (2*‖v i-w i‖-‖w i‖)]
  exact (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans_eq (by ring)

theorem dot_weighted (T : ℝ) (v : Fin b.n → ℂ) : dot v (weighted b T v) = tally b T v := by
  unfold dot weighted tally
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm,Complex.conj_mul',← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re]

theorem mass_weighted (hT : 0 ≤ T) (v : Fin b.n → ℂ) :
    mass2 (weighted b T v) ≤ 3*tally b T v := by
  simp only [mass2,weighted,tally,Finset.mul_sum,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_abs,mul_pow]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [sq (|_|),mul_assoc]
  exact mul_le_mul_of_nonneg_right (low_bounds b hT i).1 (by positivity)

theorem power_weighted (hT : 0 ≤ T) (v : Fin b.n → ℂ) :
    T * power b.E (weighted b T v) ≤ 4*tally b T v := by
  simp only [power,weighted,tally,Finset.mul_sum,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_abs,mul_pow]
  refine Finset.sum_le_sum fun i _ => ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right (low_bounds b hT i).2
    (show 0 ≤ |low b T i| * ‖v i‖^2 by positivity))
  exact le_of_eq (by ring)

end Nematic.Velocity
