module

public import Nematic.RadixCancel

/-!
# A simultaneous tolerance check on the boundary prefixes of runs
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Radix

open Finset

variable {n w b d q k x y i : ℕ}

/-- Every prefix is measured twice, with opposite signs. -/
def covers (w n q x y : ℕ) :=
  geMask (w-1) n (scan w n x + splash w n q) (scan w n y)

def slack (w n q k x y : ℕ) :=
  let mask := covers w n q x y &&& covers w n q y x
  let edge := k ^^^ (k >>> w)
  limb w mask (n-1) == ones w && trim w n (edge &&& mask) == trim w n edge

theorem covers_eq (hw : b+d+2 ≤ w) (hq : q < 2^b)
    (hx : ∀ j < 2^d, limb w x j < 2^b)
    (hy : ∀ j < 2^d, limb w y j < 2^b)
    (hi : i < 2^d) :
    limb w (covers w (2^d) q x y) i =
      if ∑ j ∈ range (i+1), limb w y j ≤ (∑ j ∈ range (i+1), limb w x j) + q then
        ones w else 0 := by
  cases w with
  | zero => omega
  | succ w =>
    have h₁ : b+d+1 ≤ w := by omega
    have h₂ : q < 2^(b+d) := hq.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have h₃ : q < 2^(w+1) := h₂.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have h (j : ℕ) (hj : j < 2^d) :
        limb (w+1) (scan (w+1) (2^d) x) j + limb (w+1) (splash (w+1) (2^d) q) j < 2^w := by
      rw [scan_eq (by omega) (by omega) hj hx,limb_splash (by omega) h₃ hj]
      apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide) h₁)
      rw [pow_succ,mul_two]
      exact Nat.add_lt_add (sum_lt hj (fun _ hl => hx _ (by omega)) le_rfl) h₂
    have h₄ : ∑ j ∈ range (i+1), limb (w+1) y j < 2^w :=
      sum_lt hi (fun _ hl => hy _ (by omega)) (by omega)
    rw [covers,Nat.add_sub_cancel,geMask_eq hi,limb_add
      (fun j hj => (h j hj).trans (pow_lt_pow_right₀ (by decide) (Nat.lt_succ_self _))) hi,
      Nat.mod_eq_of_lt (h i hi),scan_eq (by omega) (by omega) hi hy,Nat.mod_eq_of_lt h₄,
      scan_eq (by omega) (by omega) hi hx,limb_splash (by omega) h₃ hi]

theorem slack_spec (hw : b+d+2 ≤ w) (hq : q < 2^b)
    (hx : ∀ j < 2^d, limb w x j < 2^b)
    (hy : ∀ j < 2^d, limb w y j < 2^b)
    (hs : slack w (2^d) q k x y = true) (hi : i < 2^d) :
    (|(∑ j ∈ range (i+1), (limb w x j:ℝ)) - ∑ j ∈ range (i+1), (limb w y j:ℝ)| ≤ q) ∨
    (i+1 < 2^d ∧ limb w k i = limb w k (i+1)) := by
  simp only [slack,Bool.and_eq_true,beq_iff_eq] at hs
  let u := covers w (2^d) q x y &&& covers w (2^d) q y x
  by_cases he : limb w u i = 0
  · right
    constructor
    · by_contra! h
      have hl := hs.1
      rw [show 2^d-1=i by omega,he,ones_eq] at hl
      have : 1 < (2:ℕ)^w := one_lt_pow₀ (by decide) (by omega)
      omega
    have h := congrArg (fun a => limb w a i) hs.2
    rw [limb_mod hi,limb_mod hi,limb_and,he,Nat.and_zero,limb_xor] at h
    exact (Nat.xor_eq_zero_iff.mp h.symm).trans (by simpa using limb_right w k i 1)
  left
  unfold u at he
  rw [limb_and,covers_eq hw hq hx hy hi,covers_eq hw hq hy hx hi] at he
  split at he
  next h₁ =>
    split at he
    next h₂ =>
      have ha : ∑ j ∈ range (i+1), (limb w y j:ℝ) ≤
          (∑ j ∈ range (i+1), (limb w x j:ℝ)) + q := by exact_mod_cast h₁
      have hb : ∑ j ∈ range (i+1), (limb w x j:ℝ) ≤
          (∑ j ∈ range (i+1), (limb w y j:ℝ)) + q := by exact_mod_cast h₂
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    next => simp at he
  next => simp at he

/-- Discrete integration by parts. Only the sum at the end of each constant
run needs to be small. No monotonicity or uniqueness of keys is required. -/
theorem telescope_error {k : ℕ → ℕ} {x : ℕ → ℝ} {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : ∀ i < n, |∑ j ∈ range (i+1), x j| ≤ u ∨ (i+1<n ∧ k i = k (i+1)))
    (f : ℕ → ℝ) (hf : ∀ i < n, |f (k i)| ≤ v) :
    ∑ i ∈ range n, x i * f (k i) ≤ n * (u * (v+v)) := by
  let D (i : ℕ) := ∑ j ∈ range i, x j
  let F (i : ℕ) := if i<n then f (k i) else 0
  have hF (i : ℕ) : |F i| ≤ v := by
    unfold F
    split
    next hi => exact hf i hi
    next => simpa using hv
  have ht (i : ℕ) (hi : i < n) : D (i+1)*(F i-F (i+1)) ≤ u*(v+v) := by
    rcases h i hi with ha|⟨hl,he⟩
    · apply (le_abs_self _).trans
      rw [abs_mul]
      exact mul_le_mul ha ((abs_sub _ _).trans (add_le_add (hF i) (hF _)))
        (abs_nonneg _) hu
    · simp only [F,ite_eq_left hi,ite_eq_left hl,he,sub_self,mul_zero]
      positivity
  calc
    _ = ∑ i ∈ range n, ((D (i+1)*F (i+1) - D i*F i) + D (i+1)*(F i - F (i+1))) := by
      refine sum_congr rfl fun i hi => ?_
      rw [show f (k i) = F i by simp [F,mem_range.mp hi]]
      simp only [D,sum_range_succ]
      ring
    _ ≤ _ := by
      rw [sum_add_distrib,sum_range_sub (fun i => D i*F i)]
      have hz : D 0 = 0 := by simp [D]
      have hn : F n = 0 := by simp [F]
      rw [hn,mul_zero,hz,zero_mul,sub_zero,zero_add]
      simpa using sum_le_sum (s:=range n) (fun i hi => ht i (mem_range.mp hi))

end Nematic.Radix
