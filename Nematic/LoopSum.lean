module

public import Nematic.Cooling

/-!
# Exact time-zero loop expectations at finite and zero temperature
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Loops

open Matrix

variable {X : Type} [Fintype X] {E : Bonds X} {J K : ℝ}

def Z (X : Type) [Fintype X] : Op X := diagonal fun σ => (observable σ:ℂ)

theorem trace_z (A : Op X) (q : ℕ) :
    (Z X ^ q * A).trace = traceWith A (fun σ => ((observable σ ^ q : ℝ):ℂ)) := by
  simp [traceWith,Z,diagonal_pow,trace,diagonal_mul,mul_comm]

theorem term_nonneg (hi : Interior J K) (E : Bonds X) {β : ℝ} (hb : 0 ≤ β) (q n : ℕ) :
    0 ≤ term E J K β q n := by
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun w _ => ?_)
  have hh : 0 ≤ productRate J K w := Finset.prod_nonneg fun t _ =>
    by unfold intensity; split; exact hi.1.le; exact hi.2.le
  have hs : 0 ≤ statistic w q := by
    unfold statistic
    split
    · exact zero_le_one
    exact Finset.sum_nonneg fun _ _ => pow_nonneg (fraction_nonneg w _) _
  positivity

theorem term_trace (E : Bonds X) (J K β : ℝ) {q : ℕ} (hq : order q) (n : ℕ) :
    oneWeight q * term E J K β q n =
      (β^n / (n.factorial:ℝ)) * (Z X ^ q * drive J K E ^ n).trace.re := by
  rw [term,mul_left_comm,drive_power,Finset.mul_sum,Matrix.mul_sum,Matrix.trace_sum,
    Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Matrix.mul_smul,trace_smul,trace_z,insertion w hq,smul_eq_mul,
    Complex.re_ofReal_mul,Complex.ofReal_re]
  ring

theorem term_series (h : Simple E) (J K β : ℝ) {q : ℕ} (hq : order q) :
    HasSum (term E J K β q)
      ((spectralSum (drive_hermitian h J K) (boltzmann (drive_hermitian h J K) β) (Z X ^ q)).re / oneWeight q) := by
  apply ((thermal_series (drive_hermitian h J K) (Z X ^ q) β).div_const (oneWeight q)).congr_fun
  intro n
  rw [← term_trace E J K β hq n,mul_div_cancel_left₀ _ (weight_pos hq).ne']

theorem terms_zero (h : Simple E) (J K β : ℝ) :
    (∑' n, term E J K β 0 n) = partition (drive_hermitian h J K) β := by
  rw [(term_series h J K β (q:=0) (Or.inl rfl)).tsum_eq,weight_zero,pow_zero,spectral_re]
  simp [ev_one,vec_unit,partition]

theorem occupation_limit (h : Simple E) (J K : ℝ) {q : ℕ} (hq : order q) :
    Tendsto (fun β => occupation E J K β q) atTop
      (𝓝 ((moment (cold h J K) (Z X ^ q)).re / oneWeight q)) := by
  apply ((thermal_limit (drive_hermitian h J K) (Z X^q)).div_const (oneWeight q)).congr
  intro β
  rw [occupation,terms_zero h,(term_series h J K β hq).tsum_eq,div_right_comm]

end Nematic.Loops
