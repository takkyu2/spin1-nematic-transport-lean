module

public import Nematic.MirrorRadius
public import Nematic.LightCone

/-!
# A quantitative two-dimensional capacity estimate by disjoint square annuli
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.RP

open Matrix
open scoped ComplexOrder MatrixOrder


open Response

def dropAt (n k : ℕ) (x : Cell) (b : Bool) :=
  tent (scale n k) (radius x) - tent (scale n k) (radius (x+step b))

theorem layers {n i j : ℕ} (h : i < j) (x : Cell) (b : Bool) :
    dropAt n i x b * dropAt n j x b = 0 := by
  have hc := scale_gap n h
  have hr := radius_step x b
  by_cases ht : 2*scale n i ≤ radius x ∧ 2*scale n i ≤ radius (x+step b)
  · rw [dropAt,tent_zero ht.1,tent_zero ht.2,sub_self,zero_mul]
  conv_lhs => rhs; unfold dropAt
  rw [tent_flat (scale_pos n j) (by omega),
    tent_flat (scale_pos n j) (by omega),sub_self,mul_zero]

theorem bump_sq (n : ℕ) (x : Cell) (b : Bool) :
    (bump n x - bump n (x+step b))^2 =
    (∑ k ∈ Finset.range (n+1), (dropAt n k x b)^2) / (n+1:ℝ)^2 := by
  rw [bump,bump,← sub_div,div_pow,← Finset.sum_sub_distrib]
  congr 1
  change (∑ k ∈ Finset.range (n+1), dropAt n k x b)^2 = _
  rw [sq,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mul_sum,Finset.sum_eq_single i,sq]
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with h|h
    · rw [mul_comm,layers h]
    exact layers h x b
  exact fun he => (he hi).elim

variable {X : Type} [Fintype X]

theorem layer_sum (p : X ↪ Cell) (n k : ℕ) (b : Bool) :
    ∑ i, (dropAt n k (p i) b)^2 ≤ 49 := by
  let s := scale n k
  let D := Finset.univ.filter fun i : X => radius (p i) ≤ 2*s
  have hs : 0 < s := scale_pos n k
  have hc : D.card ≤ (7*s)^2 := by
    have he : D.map p ⊆ cube (2*s+1) := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
      have hd := (Finset.mem_filter.mp hi).2
      rw [in_cube]
      unfold radius at hd
      omega
    have hh := Finset.card_le_card he
    rw [Finset.card_map,cube_card] at hh
    exact hh.trans (Nat.pow_le_pow_left (by omega) _)
  have hz (i : X) (hi : i ∉ D) : dropAt n k (p i) b = 0 := by
    have ht : 2*s < radius (p i) := by simpa [D] using hi
    have hh := radius_step (p i) b
    change tent s _ - tent s _ = _
    rw [tent_zero (by omega),tent_zero (by omega),sub_self]
  rw [← Finset.sum_subset (Finset.subset_univ D) (fun i _ hi => by simp [hz i hi])]
  have ha (i : X) : dropAt n k (p i) b ^ 2 ≤ (1/(s:ℝ))^2 := by
    rw [← sq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr
      (tent_step hs (radius_step (p i) b).1 (radius_step (p i) b).2)
  apply (Finset.sum_le_sum fun i (_ : i ∈ D) => ha i).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right
    (show (D.card:ℝ) ≤ (7*s:ℝ)^2 by exact_mod_cast hc) (sq_nonneg _)).trans_eq
  field_simp
  ring

theorem capacity (p : X ↪ Cell) (n : ℕ) (b : Bool) :
    ∑ i, (bump n (p i) - bump n (p i+step b))^2 ≤ 49 / (n+1:ℝ) := by
  simp only [bump_sq,← Finset.sum_div]
  rw [Finset.sum_comm]
  refine (div_le_div_of_nonneg_right
    (Finset.sum_le_sum (s:=Finset.range (n+1)) fun k _ => layer_sum p n k b)
    (sq_nonneg _)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  field_simp

end Nematic.RP
