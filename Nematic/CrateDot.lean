module

public import Nematic.CrateReverse

/-!
# Scalar products from a middle coefficient in a signed convolution
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Crate

open Radix Finset

variable {n t w p q : ℕ}

def mix (n : ℕ) (f g : ℕ → ℤ) (j : ℕ) :=
  ∑ i ∈ range n, if i ≤ j ∧ j-i < n then f i * g (j-i) else 0

theorem middle (n : ℕ) (f g : ℕ → ℤ) :
    mix n f g (n-1) = ∑ i ∈ range n, f i * g (n-1-i) :=
  sum_congr rfl fun i hi => ite_eq_left (by have := mem_range.mp hi; omega)

theorem product (w n : ℕ) (f g : ℕ → ℤ) :
    encode w n f * encode w n g = encode w (n+n) (mix n f g) := by
  unfold encode mix
  simp_rw [sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  rw [mul_sum]
  simp only [ite_mul,zero_mul,← sum_filter]
  refine sum_bij (fun j _ => i+j) ?_ (by intros; omega) ?_ ?_
  · intro j hj
    have := mem_range.mp hj
    simp only [mem_filter,mem_range]
    omega
  · intro b hb
    simp only [mem_filter,mem_range] at hb
    exact ⟨b-i,mem_range.mpr (by omega),by omega⟩
  · intro j _
    rw [Nat.add_sub_cancel_left,pow_add]
    ring

theorem abs_mix (n p q a b j : ℕ) :
    |mix n (signed p a) (signed q b) j| < (2:ℤ)^(p+q+layers n+1) := by
  refine (abs_sum_le_sum_abs ..).trans_lt ?_
  calc
    _ ≤ ∑ _i ∈ range n, (2:ℤ)^p*2^q := by
      refine sum_le_sum fun i _ => ?_
      split
      · rw [abs_mul]
        exact mul_le_mul (signed_bound ..) (signed_bound ..) (abs_nonneg _) (by positivity)
      · simp
    _ = (n:ℤ) * (2^p*2^q) := by simp
    _ ≤ 2^layers n * (2^p*2^q) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast deep n) (by positivity)
    _ < _ := by rw [← pow_add,← pow_add]; exact pow_lt_pow_right₀ (by decide) (by omega)

def overlap (n p q a b : ℕ) : ℤ :=
  if n = 0 then 0 else
  let w := p+q+layers n+2
  let z := signedLine w n p a * signedLine w n q (reverse q n b)
  signed w (write w w (n+n) z) (n-1)

theorem overlap_eq (n p q a b : ℕ) :
    overlap n p q a b = ∑ i ∈ range n, signed p a i * signed q b i := by
  by_cases hn : n = 0
  · simp [hn,overlap]
  simp only [overlap,hn,ite_false]
  have hw : 0 < p+q+layers n+2 := by omega
  rw [line_spec hw (by omega),line_spec hw (by omega),product,signed,
    recover hw hw le_rfl _ (by omega : n-1 < n+n),add_sub_cancel_right,middle]
  · refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    cases q with
    | zero => simp [signed,limb_eq]
    | succ q =>
      rw [reverse_eq (by omega) (by omega : n-1-i < n),show n-1-(n-1-i)=i by omega]
  · intro j _
    exact abs_mix ..

open Shape

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] [Shape X] [Shape Y] [Shape Z]


def Pack.dot (u v : Pack X) := overlap (size X) u.width v.width u.data v.data

theorem Pack.dot_eq (u v : Pack X) : u.dot v = ∑ i, u.get i * v.get i := by
  rw [Pack.dot,overlap_eq,← Shape.sum (X:=X)]
  rfl

end Nematic.Crate
