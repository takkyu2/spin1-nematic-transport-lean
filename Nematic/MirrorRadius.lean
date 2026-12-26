module

public import Nematic.WeightedEmbedding

/-!
# Square cutoffs of vanishing Dirichlet cost around a bond reflection
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.RP

open Matrix
open scoped ComplexOrder MatrixOrder


def reflect (z : Cell) : Cell := (-1-z.1,z.2)
def radius (z : Cell) : ℕ := max (max z.1 (-1-z.1)).toNat z.2.natAbs

theorem reflect_sq (x : Cell) : reflect (reflect x) = x := by ext <;> simp [reflect]

theorem reflect_rad (x : Cell) : radius (reflect x) = radius x := by
  simp [reflect,radius,max_comm]

theorem radius_step (x : Cell) (b : Bool) :
    radius (x+step b) ≤ radius x+1 ∧ radius x ≤ radius (x+step b)+1 := by
  cases b <;> simp only [radius,step,Prod.fst_add,Prod.snd_add,Bool.false_eq_true,ite_false,
    ite_true] <;> omega

def tent (s r : ℕ) : ℝ := (min s (2*s-r) : ℕ) / (s:ℝ)

theorem tent_flat {s r : ℕ} (hs : 0 < s) (hr : r ≤ s) : tent s r = 1 := by
  rw [tent,min_eq_left (by omega),div_self (by positivity)]

theorem tent_zero {s r : ℕ} (hr : 2*s ≤ r) : tent s r = 0 := by
  simp [tent,Nat.sub_eq_zero_of_le hr]

theorem tent_step {s r t : ℕ} (hs : 0 < s) (hr : t ≤ r+1) (ht : r ≤ t+1) :
    |tent s r - tent s t| ≤ 1 / (s:ℝ) := by
  rw [tent,tent,← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ) < s)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [abs_le]
  constructor
  · have h : min s (2*s-t) ≤ 1 + min s (2*s-r) := by omega
    have he : ((min s (2*s-t) : ℕ):ℝ) ≤ 1 + ↑(min s (2*s-r)) := by exact_mod_cast h
    linarith
  · rw [sub_le_iff_le_add]
    exact_mod_cast (by omega : min s (2*s-r) ≤ 1+min s (2*s-t))

def scale (n k : ℕ) := (n+1)*2^k

theorem scale_pos (n k : ℕ) : 0 < scale n k := by unfold scale; positivity

theorem scale_ge (n k : ℕ) : n+1 ≤ scale n k :=
  Nat.le_mul_of_pos_right _ (by positivity)

theorem scale_mono (n : ℕ) {k l : ℕ} (h : k ≤ l) : scale n k ≤ scale n l :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)

theorem scale_gap (n : ℕ) {k l : ℕ} (h : k < l) : 2*scale n k ≤ scale n l := by
  refine le_trans (le_of_eq ?_) (scale_mono n (show k+1 ≤ l from h))
  unfold scale
  ring

def R (n : ℕ) := scale n (n+1)
def bump (n : ℕ) (x : Cell) :=
  (∑ k ∈ Finset.range (n+1), tent (scale n k) (radius x)) / (n+1:ℝ)

theorem bump_invariant (n : ℕ) (x : Cell) : bump n (reflect x) = bump n x := by
  simp only [bump,reflect_rad]

theorem bump_zero {n : ℕ} {x : Cell} (h : R n ≤ radius x) : bump n x = 0 := by
  unfold bump
  rw [Finset.sum_eq_zero (fun k hk => tent_zero
    ((scale_gap n (Finset.mem_range.mp hk)).trans h)),zero_div]

theorem bump_flat {n : ℕ} {x : Cell} (h : radius x ≤ n+1) : bump n x = 1 := by
  have he (k) := tent_flat (scale_pos n k) (h.trans (scale_ge n k))
  simp [bump,he]
  positivity

theorem bump_limit (x : Cell) : ∀ᶠ n in atTop, bump n x = 1 :=
  (eventually_ge_atTop (radius x)).mono fun _ h => bump_flat (by omega)

end Nematic.RP
