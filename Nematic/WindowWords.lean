module

public import Nematic.WindowScale
public import Nematic.OrderLift

/-!
# Insertion of any number of zero-mode colour projectors
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Loops

open Matrix


variable {L M : ℕ} {J K : ℝ} {m : Table (Site L)}

def raw (L : ℕ) : Op (Site L) :=
  ((volume L:ℂ)⁻¹) • ∑ x : Site L, unitOp x (0,0)

def mixed (m : Table (Site L)) (w : Word (Site L)) (n : ℕ) :=
  (moment m (wordOp w * raw L ^ n)).re

theorem mixed_zero (h : Rep m) (w : Word (Site L)) : mixed m w 0 = (m w).re := by
  rw [mixed,pow_zero,mul_one,h.word]

theorem mixed_step (m : Table (Site L)) (w : Word (Site L)) (n : ℕ) :
    mixed m w (n+1) = block L (fun x => mixed m (w ++ [(x,0,0)]) n) := by
  rw [mixed,pow_succ',← Matrix.mul_assoc]
  simp only [raw,mul_smul_comm,smul_mul_assoc,Finset.mul_sum,Finset.sum_mul,
    moment_smul,moment_sum,← Complex.ofReal_inv,Complex.re_ofReal_mul,Complex.re_sum,
    block,smul_eq_mul,Finset.mul_sum,mixed,wordOp_append,wordOp_cons,wordOp_nil,mul_one]

theorem mixed_swap (m : Table (Site L)) (w : Word (Site L)) (x y : Site L) (n : ℕ) :
    mixed m (w ++ [(x,0,0)] ++ [(y,0,0)]) n =
      mixed m (w ++ [(y,0,0)] ++ [(x,0,0)]) n := by
  by_cases h : x = y
  · rw [h]
  simp only [mixed,List.append_assoc,wordOp_append,List.cons_append,List.nil_append,wordOp_cons,
    wordOp_nil,mul_one,unitOp_commute h]

theorem one_bound (hL : Even (L+3)) (hk : 0 < K) (ht : 0 ≤ K+2*J) (hu : 0 ≤ -J)
    (hm : Ground J K (torus L).edges m) (h : M ≤ L) (w : Word (Site L)) :
    dist (sample M (fun x => probe m w (project L x))) (block L (probe m w)) ≤ 4 * err J K M := by
  rw [sample]
  rw [← block_const M (block L (probe m w))]
  refine dist_block fun i => ?_
  have he (j : Site M) : project L (liftSite M j - liftSite M i) =
      embed L M (-project L (liftSite M i)) j := by
    simp [embed,project,sub_eq_neg_add]
  simp only [he]
  exact global_bound hL hk ht hu hm h _ w

theorem sample_block (M L : ℕ) (f : Cell → Site L → ℝ) :
    sample M (fun x => block L (f x)) = block L (fun i => sample M (fun x => f x i)) := by
  unfold sample
  simp_rw [block_comm M L]

theorem many_bound (hL : Even (L+3)) (hk : 0 < K) (ht : 0 ≤ K+2*J) (hu : 0 ≤ -J)
    (hm : Ground J K (torus L).edges m) (h : M ≤ L) (w : Word (Site L)) (n : ℕ) :
    dist (sample M (fun x => mixed m (w ++ [(project L x,0,0)]) n)) (mixed m w (n+1))
      ≤ 4 * err J K M := by
  induction n generalizing w with
  | zero =>
    rw [mixed_step]
    simp only [mixed_zero (show Rep m from ensemble_family hm.1)]
    exact one_bound hL hk ht hu hm h w
  | succ n ih =>
    rw [mixed_step m w (n+1)]
    conv => lhs; lhs; rhs; ext x; rw [mixed_step]
    rw [sample_block]
    refine dist_block fun y => ?_
    simp only [mixed_swap m w (project L _) y]
    exact ih _

end Nematic.Loops
