module

public import Nematic.Probes

/-!
# A common determinacy estimate for window, plane-wave and optical moments
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Response

open Matrix
open scoped InnerProductSpace


theorem factorial_estimate (j : ℕ) :
    ((j:ℝ)+1)^4 * (144^(2*j+1) * ((2*j+1).factorial : ℝ)) ≤
      288 * (2304 * ((j:ℝ)+1))^(2*j) := by
  have h1 : (j:ℝ)+1 ≤ 2^j := by
    exact_mod_cast (Nat.lt_two_pow_self (n:=j) : j+1 ≤ 2^j)
  have h2 : (((2*j+1).factorial : ℕ):ℝ) ≤ (2 * ((j:ℝ)+1))^(2*j+1) := by
    have hh : (2*j+1).factorial ≤ (2*(j+1))^(2*j+1) :=
      (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (by omega) _)
    exact_mod_cast hh
  have h3 : ((j:ℝ)+1)^5 ≤ (8:ℝ)^(2*j) := by
    calc
      _ ≤ ((j:ℝ)+1)^6 := pow_le_pow_right₀ (by simp) (by decide)
      _ ≤ ((2:ℝ)^j)^6 := by gcongr
      _ = _ := by rw [← pow_mul,show j*6 = 3*(2*j) by ring,pow_mul]; norm_num
  calc
    _ ≤ ((j:ℝ)+1)^4 * (144^(2*j+1) * (2*((j:ℝ)+1))^(2*j+1)) := by gcongr
    _ = 288 * (((j:ℝ)+1)^5 * (288 * ((j:ℝ)+1))^(2*j)) := by
      rw [← mul_pow,show (144:ℝ)*(2*((j:ℝ)+1)) = 288*(j+1) by ring,pow_succ _ (2*j)]
      ring
    _ ≤ 288 * ((8:ℝ)^(2*j) * (288 * ((j:ℝ)+1))^(2*j)) := by gcongr
    _ = _ := by rw [← mul_pow,← mul_assoc (8:ℝ) 288]; norm_num

def weighted (J : ℝ) (ω : State) (A : Mat) (b : Cell → ℝ) (j : ℕ) :=
  ∑ z ∈ cube (2*j+1), b z * kernelAt J ω A j z

theorem weighted_growth {J : ℝ} {ω : State} (ht : 0 ≤ 1+2*J) (hu : 0 ≤ -J)
    (h : TI ω) (A : Mat) {b : Cell → ℝ} {M : ℝ} (hm : 0 ≤ M)
    (hb : ∀ j : ℕ, ∀ z ∈ cube (2*j+1), |b z| ≤ M * ((j:ℝ)+1)^2) :
    SpinKubo.Growth (weighted J ω A b) := by
  have ha := scale_nonneg A
  refine ⟨16*M*2*scale A^2*288,2304,by positivity,by norm_num,fun j => ?_⟩
  have hc : ((cube (2*j+1)).card : ℝ) ≤ 16*((j:ℝ)+1)^2 := by
    rw [cube_card]
    push_cast
    nlinarith [Nat.cast_nonneg (α:=ℝ) j]
  calc
    _ ≤ ∑ _ ∈ cube (2*j+1), M * ((j:ℝ)+1)^2 * (2 * scale A * rate A (2*j+1)) := by
      apply Finset.sum_le_sum
      intro z hz
      apply le_trans (le_abs_self _)
      rw [abs_mul]
      exact mul_le_mul (hb _ _ hz) (comm_bound ht hu h A A _ _) (abs_nonneg _) (by positivity)
    _ = ((cube (2*j+1)).card : ℝ) * (M * ((j:ℝ)+1)^2 * (2 * scale A * rate A (2*j+1))) := by
      rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ 16*((j:ℝ)+1)^2 * (M * ((j:ℝ)+1)^2 * (2 * scale A * rate A (2*j+1))) :=
      mul_le_mul_of_nonneg_right hc (by have := rate_nonneg A (2*j+1); positivity)
    _ = (16*M*2*scale A^2) * (((j:ℝ)+1)^4 * (144^(2*j+1) * ((2*j+1).factorial : ℝ))) := by
      unfold rate; ring
    _ ≤ _ := by
      rw [mul_assoc (16*M*2*scale A^2) 288]
      exact mul_le_mul_of_nonneg_left (factorial_estimate _) (by positivity)

theorem weighted_growth_bounded {J : ℝ} {ω : State} (ht : 0 ≤ 1+2*J) (hu : 0 ≤ -J)
    (h : TI ω) (A : Mat) {b : Cell → ℝ} {M : ℝ} (hm : 0 ≤ M) (hb : ∀ z, |b z| ≤ M) :
    SpinKubo.Growth (weighted J ω A b) :=
  weighted_growth ht hu h A hm fun j z _ =>
    (hb z).trans (le_mul_of_one_le_right hm (one_le_pow₀ (by simp)))

end Nematic.Response
