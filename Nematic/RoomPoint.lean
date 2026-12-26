module

public import Nematic.HalfGain

/-!
# Identification of the local commutator with the four incident links
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.RP

open Matrix
open scoped ComplexOrder MatrixOrder


variable {n : ℕ}

theorem two_free (u : ℝ) {i j k : Half n} (hi : i ≠ k) (hj : j ≠ k) (a : Ind) :
    Commute (two u i j) (unitOp k a) := by
  have h1 (b) : Commute (unitOp i b) (unitOp k a) := unitOp_commute hi _ _
  have h2 (b) : Commute (unitOp j b) (unitOp k a) := unitOp_commute hj _ _
  unfold two
  split
  · exact (Commute.sum_left _ _ _ fun b _ =>
      (h1 b).mul_left (((h2 b).smul_left (1-u)).add_left ((h2 b.swap).smul_left u))).smul_left _
  simp

theorem bracket_sum {I α : Type} [Fintype I] (s : Finset α) (f : α → M I) (B : M I) :
    bracket (∑ i ∈ s, f i) B = ∑ i ∈ s, bracket (f i) B := by
  simp [bracket,Finset.sum_sub_distrib,Finset.sum_mul,Finset.mul_sum]

theorem bracket_single (u : ℝ) (k : Half n) (a : Ind) :
    bracket (halfGain u n) (unitOp k a) =
      bracket (∑ j, (two u k j + two u k j)) (unitOp k a) := by
  let f (i j : Half n) := bracket (two u i j) (unitOp k a)
  have he (i j : Half n) :
      f i j = (if i=k then f k j else 0) + (if j=k then f k i else 0) := by
    by_cases hi : i = k
    · subst i
      by_cases hj : j = k
      · subst j; simp [f,two,irreflexive,bracket]
      simp [hj]
    by_cases hj : j = k
    · subst j; simp only [ite_eq_right hi,ite_true,zero_add,f,two_comm u i k]
    simp [hi,hj,f,bracket_comm (two_free u hi hj a)]
  have h : ∑ i, ∑ j, f i j = (∑ j, f k j) + ∑ i, f k i := by
    conv_lhs => arg 2; ext i; arg 2; ext j; rw [he i j]
    simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    congr 1
    rw [Finset.sum_comm]
    simp
  simp only [halfGain,bracket_sum]
  apply h.trans
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by simp [bracket,f,add_mul,mul_add]; abel


end Nematic.RP
