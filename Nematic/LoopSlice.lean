module

public import Nematic.LoopColours

/-!
# Time-zero occupation powers from a diagonal one-colour probe
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Loops

open Matrix

variable {I : Type} [Fintype I]

def value (p : I → ℝ) (s : I → C) := ∑ i, p i * colour (s i)

theorem second (p : I → ℝ) :
    ∑ s, (value p s)^2 = (2/9) * (3:ℝ)^Fintype.card I * ∑ i, p i ^ 2 := by
  have h (s) : value p s ^ 2 =
      ∑ i, ∑ j, (p i * p j) * (colour (s i)*colour (s j)) := by
    rw [value,sq,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [h]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,colours_two,mul_ite,mul_zero,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true]
  ring

theorem third (p : I → ℝ) :
    ∑ s, (value p s)^3 = (2/27) * (3:ℝ)^Fintype.card I * ∑ i, p i ^ 3 := by
  have h (s) : value p s ^ 3 =
      ∑ i, ∑ j, ∑ k, (p i*p j*p k) * (colour (s i) * (colour (s j)*colour (s k))) := by
    rw [value,pow_succ',sq,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [Finset.mul_sum,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [h]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs =>
    arg 2
    ext s
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2
    ext k
    rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,colours_three,ite_and,mul_ite,mul_zero,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true]
  ring

variable {X : Type} [Fintype X] {E : Bonds X} {n : ℕ}

def observable (σ : Config X) : ℝ := (Fintype.card X : ℝ)⁻¹ * ∑ x, colour (σ x)

theorem observe_paint (w : History E n) (c : Loop w → C) :
    observable (paint w c 0) = value (fraction w) c := by
  simp only [observable,value,fraction,mul_assoc,Finset.sum_mul,← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [paint,ite_mul]

theorem weight_zero : oneWeight 0 = 1 := by norm_num [oneWeight,C]
theorem weight_pos {q : ℕ} (h : order q) : 0 < oneWeight q := by
  rcases h with rfl|rfl|rfl <;> norm_num [weight_zero,weight_two,weight_three]

theorem count_colours (w : History E n) {q : ℕ} (h : order q) :
    ∑ c : Loop w → C, (observable (paint w c 0))^q =
      oneWeight q * 3^(Fintype.card (Loop w)) * statistic w q := by
  simp only [observe_paint]
  rcases h with rfl|rfl|rfl
  · simp [statistic,weight_zero,C]
  · simp only [weight_two,second,statistic,slicePower,OfNat.ofNat_ne_zero,ite_false]
  · simp only [weight_three,third,statistic,slicePower,OfNat.ofNat_ne_zero,ite_false]

end Nematic.Loops
