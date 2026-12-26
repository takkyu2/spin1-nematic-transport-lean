module

public import Nematic.RadixScan

/-!
# Equality of signed linear combinations by routing and prefix summation
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Radix

open Finset

def tally (w b d x : ℕ) (f : ℕ → ℝ) :=
  ∑ i ∈ range (2^d), (((limb w x i % 2^b:ℕ):ℝ) - (2:ℝ)^(b-1)) *
    f (limb w x i / 2^b)

def certify (w b d x : ℕ) (s : List (ℕ × ℕ)) :=
  let n := 1 <<< d
  let a := route w d s x
  balance w n (extract w n a b (w-b)) (small b w n a) (splash w n (1 <<< (b-1)))

theorem certified {w b d x : ℕ} {s : List (ℕ × ℕ)}
    (hw : b+d < w) (hb : 0 < b) (h : certify w b d x s = true) (f : ℕ → ℝ) :
    tally w b d x f = 0 := by
  let n := 2^d
  let a := route w d s x
  have h' : 0 < w := by omega
  have hb' : 2^(b-1) < (2:ℕ)^b := pow_lt_pow_right₀ (by decide) (by omega)
  have h₁ : ∀ i < n, limb w (small b w n a) i < 2^b := by
    intro i hi
    rw [small_eq h' (by omega) hi]
    exact Nat.mod_lt _ (by positivity)
  have h₂ : ∀ i < n, limb w (splash w n (2^(b-1))) i < 2^b := by
    intro i hi
    rw [limb_splash h' (hb'.trans (pow_lt_pow_right₀ (by decide) (by omega))) hi]
    exact hb'
  simp only [certify,Nat.shiftLeft_eq,one_mul] at h
  have ht := balanced hw (by omega) h₁ h₂ h f
  unfold tally
  let g := fun z : ℕ => ((z % 2^b:ℕ) - (2:ℝ)^(b-1)) * f (z / 2^b)
  rw [← route_sum h' d s x g]
  apply Eq.trans _ ht
  refine sum_congr rfl fun i hi => ?_
  replace hi := mem_range.mp hi
  have hr : limb w a i / 2^b < 2^(w-b) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity),← pow_add,Nat.sub_add_cancel (by omega)]
    exact lt ..
  change g (limb w a i) = _ * f (limb w (extract w n a b (w-b)) i)
  rw [small_eq h' (by omega) hi,limb_splash h'
    (hb'.trans (pow_lt_pow_right₀ (by decide) (by omega))) hi,
    slice hi h' (by omega),Nat.mod_eq_of_lt hr,Nat.cast_pow,Nat.cast_ofNat]

/-- Two keys each with a cancelling pair. -/
example : certify 12 4 2 0x02a01502601b [(1,2)] = true := by decide +kernel

/-- Changing one unit breaks the identity. -/
example : certify 12 4 2 0x02a01502601c [(1,2)] = false := by decide +kernel

end Nematic.Radix
