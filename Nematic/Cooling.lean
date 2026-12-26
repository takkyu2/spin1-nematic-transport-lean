module

public import Nematic.GroundTrace

/-!
# Power series, positive partition function and cooling in fixed volume
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Loops

open Matrix


variable {X : Type} [Fintype X] {H : Op X}

def boltzmann (h : H.IsHermitian) (β : ℝ) (i : Config X) := Real.exp (β * level h i)
def partition (h : H.IsHermitian) (β : ℝ) := ∑ i, boltzmann h β i

theorem partition_pos (h : H.IsHermitian) (β : ℝ) : 0 < partition h β :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

theorem power_action (h : H.IsHermitian) (i : Config X) (n : ℕ) :
    H ^ n *ᵥ vec h i = ((level h i:ℂ)^n) • vec h i := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',← Matrix.mulVec_mulVec,ih,Matrix.mulVec_smul,action,
      smul_smul,pow_succ]

theorem spectral_re (h : H.IsHermitian) (p : Config X → ℝ) (A : Op X) :
    (spectralSum h p A).re = ∑ i, p i * (ev (vec h i) A).re := by
  simp only [spectralSum,Complex.re_sum,Complex.re_ofReal_mul]

theorem power_trace (h : H.IsHermitian) (A : Op X) (n : ℕ) :
    (A * H^n).trace.re = ∑ i, level h i ^ n * (ev (vec h i) A).re := by
  rw [trace_diag h A (H^n) (fun i => ((level h i:ℂ)^n)) (fun i => power_action h i n)]
  simp only [Complex.re_sum,← Complex.ofReal_pow,Complex.re_ofReal_mul]

theorem thermal_series (h : H.IsHermitian) (A : Op X) (β : ℝ) :
    HasSum (fun n : ℕ => (β^n / (n.factorial:ℝ)) * (A * H^n).trace.re)
      (spectralSum h (boltzmann h β) A).re := by
  have hh (i : Config X) :
      HasSum (fun n : ℕ => (β*level h i)^n/(n.factorial:ℝ) * (ev (vec h i) A).re)
        (boltzmann h β i * (ev (vec h i) A).re) := by
    rw [boltzmann,Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (β*level h i)).mul_right (ev (vec h i) A).re
  rw [spectral_re]
  apply (hasSum_sum (s:=Finset.univ) fun i _ => hh i).congr_fun
  intro n
  rw [power_trace h,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [mul_pow]; ring

theorem exp_limit (h : H.IsHermitian) (i : Config X) :
    Tendsto (fun β => Real.exp (β * (level h i - peak h))) atTop (𝓝 (topWeight h i)) := by
  by_cases he : level h i = peak h
  · simp [topWeight,he]
  rw [topWeight,ite_eq_right he]
  exact Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg
    (sub_neg.mpr (lt_of_le_of_ne (level_le h i) he)))

theorem partition_scaled (h : H.IsHermitian) (β : ℝ) :
    partition h β / Real.exp (β*peak h) = ∑ i, Real.exp (β*(level h i-peak h)) := by
  simp only [partition,boltzmann,Finset.sum_div,mul_sub,Real.exp_sub]

theorem thermal_limit (h : H.IsHermitian) (A : Op X) :
    Tendsto (fun β => (spectralSum h (boltzmann h β) A).re / partition h β)
      atTop (𝓝 (moment (high h) A).re) := by
  have hp : Tendsto (fun β => ∑ i, Real.exp (β*(level h i-peak h))) atTop
      (𝓝 (∑ i, topWeight h i)) :=
    tendsto_finsetSum _ fun i _ => exp_limit h i
  have ht : Tendsto (fun β => ∑ i, Real.exp (β*(level h i-peak h)) * (ev (vec h i) A).re)
      atTop (𝓝 (∑ i, topWeight h i * (ev (vec h i) A).re)) :=
    tendsto_finsetSum _ fun i _ => (exp_limit h i).mul_const _
  rw [high_moment,Complex.div_ofReal_re,spectral_re]
  apply (ht.div hp (weight_sum h).ne').congr
  intro β
  simp only [Pi.div_apply]
  rw [spectral_re,← partition_scaled h β]
  have he (i) : Real.exp (β*(level h i-peak h)) * (ev (vec h i) A).re =
      (boltzmann h β i * (ev (vec h i) A).re) / Real.exp (β*peak h) := by
    rw [mul_sub,Real.exp_sub,boltzmann]; ring
  simp only [he,← Finset.sum_div]
  rw [div_div_div_cancel_right₀ (Real.exp_pos _).ne']

end Nematic.Loops
