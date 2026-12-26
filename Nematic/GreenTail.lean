module

public import Nematic.GreenRatio

/-!
# Two-sided Green bounds by telescoping hypergeometric tails
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Spectral

open Finset

variable {x : Cell} {δ k : ℕ} {s : ℝ} {R : ℕ → ℝ}

theorem denom_pos {m : ℕ} (ha : (x.1+x.2).natAbs ≤ m)
    (hb : (x.1-x.2).natAbs ≤ m) :
    0 < denom (x.1+x.2) (x.1-x.2) m := by
  have h (a : ℤ) (ha : a.natAbs ≤ m) : 0 < ((m:ℝ)+2)^2-(a:ℝ)^2 := by
    have hu : (a:ℝ) < (m:ℝ)+2 := by exact_mod_cast show a < (m:ℤ)+2 by omega
    have hv : -(a:ℝ) < (m:ℝ)+2 := by exact_mod_cast show -a < (m:ℤ)+2 by omega
    nlinarith [mul_pos (sub_pos.mpr hu) (sub_pos.mpr hv)]
  have h1 := h _ ha
  have h2 := h _ hb
  push_cast at h1 h2
  exact mul_pos (mul_pos (by norm_num) h1) h2

/-- A positive sign gives a lower enclosure. A negative sign bounds the negative
of the same Fourier coefficient, so the two inequalities share one verifier. -/
structure Tail (x : Cell) (l : ℕ) (s : ℝ) (R : ℕ → ℝ) : Prop where
  fst : (x.1+x.2).natAbs ≤ l
  snd : (x.1-x.2).natAbs ≤ l
  grow : ∃ C : ℝ, ∀ n : ℕ, l ≤ n → |R n| ≤ C * n
  step : ∀ n : ℕ, l ≤ n →
    denom (x.1+x.2) (x.1-x.2) n * (R n - s) ≤ numer n * R (n+2)

theorem Tail.bound {l : ℕ} (h : Tail x l s R) {n : ℕ} (hn : l ≤ n) :
    R n * weight n x ≤ s * weight n x + R (n+2) * weight (n+2) x := by
  have ha := le_trans h.fst hn
  have hb := le_trans h.snd hn
  apply le_of_mul_le_mul_left _ (denom_pos (x:=x) ha hb)
  have ht := mul_le_mul_of_nonneg_right (h.step _ hn) (weight_nn n x)
  linear_combination ht - R (n+2) * weight_ratio (x:=x) ha hb

theorem Tail.vanish (h : Tail x (2*k+δ) s R) (hδ : δ ≤ 1) :
    Tendsto (fun n : ℕ => R (4*n+δ) * weight (4*n+δ) x) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := h.grow
  have ht := (weight_tail x δ hδ).const_mul C
  rw [mul_zero] at ht
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [eventually_ge_atTop k] with n hn
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (weight_nn _ _),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hC _ (by omega)) (weight_nn ..)

def initial (x : Cell) (k δ : ℕ) := ∑ j ∈ range k, weight (2*j+δ) x

theorem Tail.partial (h : Tail x (2*k+δ) s R) (n : ℕ) (hn : k ≤ n) :
    s * initial x k δ + R (2*k+δ) * weight (2*k+δ) x ≤
    s * initial x n δ + R (2*n+δ) * weight (2*n+δ) x := by
  induction n, hn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    apply ih.trans
    rw [show initial x (n+1) δ = initial x n δ + weight (2*n+δ) x by
          rw [initial,initial,sum_range_succ],show 2*(n+1)+δ = 2*n+δ+2 by omega,mul_add,
          add_assoc]
    exact add_le_add_right (h.bound (n:=2*n+δ) (by omega)) _

theorem Tail.total (h : Tail x (2*k+δ) s R)
    (hδ : δ ≤ 1) (hp : (x.1+x.2+δ)%2=0) :
    s * initial x k δ + R (2*k+δ) * weight (2*k+δ) x ≤ s * green (cs x) := by
  have hc := (green_parity x hδ hp).const_mul s
  have ht : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => (show n ≤ 2*n by omega)) tendsto_id
  have hl := (hc.comp ht).add (h.vanish hδ)
  rw [add_zero] at hl
  apply ge_of_tendsto hl
  filter_upwards [eventually_ge_atTop k] with n hn
  simpa only [initial,show 2*(2*n)=4*n by omega,Function.comp_apply]
    using h.partial (2*n) (by omega)

end Nematic.Spectral
