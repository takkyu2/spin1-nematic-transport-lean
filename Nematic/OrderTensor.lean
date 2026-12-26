module

public import Nematic.OrderLaw
public import Nematic.Frame

/-!
# Tensor intensity and the second moment of the axis strength
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.OrderMean


open MeasureTheory

variable {U : Ultrafilter ℕ} {M : Joint Cell} {μ : Measure Axes} {ω : State} {A : Mat}

def quadratic (M : Joint Cell) (A : Mat) := (push A (push A M) [] []).re
def value (A : Mat) (z : Axes) := ∑ i : Ind, (A i.1 i.2).re * mon z [i]

theorem law_quad (hl : Law M μ) (hr : ∀ i j, (A i j).im = 0) :
    quadratic M A = ∫ z, value A z ^ 2 ∂μ := by
  have := hl.1
  have he (z : Axes) (i j : Ind) : mon z [i,j] = mon z [i] * mon z [j] := by
    simp [mon,axis]
  have hh (z) : value A z ^ 2 =
      ∑ i : Ind, ∑ j : Ind, (A i.1 i.2).re * (A j.1 j.2).re * mon z [i,j] := by
    simp only [value,sq,Finset.sum_mul,Finset.mul_sum,he]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hi (i j : Ind) := (mon_integrable μ [i,j]).const_mul ((A i.1 i.2).re * (A j.1 j.2).re)
  simp_rw [hh]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  simp only [quadratic,push_apply,List.nil_append,List.cons_append,Complex.re_sum,
    Complex.mul_re,hr,zero_mul,sub_zero,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  exact Finset.sum_congr rfl fun j _ => by rw [integral_const_mul,← hl.2,mul_assoc]

theorem value_cont (A : Mat) : Continuous (value A) := by
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (mon_cont [i])

theorem mon_one (z : Axes) (a b : C) : mon z [(a,b)] =
    (if a = b then (1-z.val.1)/3 else 0) + z.val.1 * z.val.2 a * z.val.2 b := by
  simp [mon,axis]

theorem mon_trace (z : Axes) : (∑ a : C, mon z [(a,a)]) = 1 := by
  have h (a : C) : mon z [(a,a)] = (1-z.val.1)/3 + z.val.1 * (z.val.2 a)^2 := by
    rw [mon_one,ite_eq_left rfl]; ring
  simp only [h,Finset.sum_add_distrib,← Finset.mul_sum,z.property.2,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num [C]
  ring

theorem value_quad (z : Axes) (a b : C) :
    value (quad a b) z =
      (if a=b then 2*z.val.1/3 else 0) - 2*z.val.1*z.val.2 a*z.val.2 b := by
  have h (c : ℂ) :
      (∑ i : Ind, ((c • (1 : Mat)) i.1 i.2).re * mon z [i]) = c.re := by
    simp [Fintype.sum_prod_type,Matrix.one_apply,mul_ite,ite_mul,apply_ite Complex.re,
      ← Finset.mul_sum,mon_trace]
  simp only [value,quad_formula,Matrix.sub_apply,Complex.sub_re,sub_mul,Finset.sum_sub_distrib,h]
  simp [Fintype.sum_prod_type,Matrix.single_apply,ite_and,apply_ite Complex.re,ite_mul]
  rw [mon_one,mon_one]
  split_ifs <;> grind

theorem tensor_value (z : Axes) :
    (∑ a : C, ∑ b : C, value (quad a b) z ^ 2) = 8/3*z.val.1^2 := by
  have he (a b : C) : value (quad a b) z ^ 2 =
      (if a=b then 4/9*z.val.1^2 - 8/3*z.val.1^2*z.val.2 a ^ 2 else 0)
      + 4*z.val.1^2*(z.val.2 a)^2*(z.val.2 b)^2 := by
    rw [value_quad]
    by_cases h : a = b
    · subst b; simp; ring
    · rw [ite_eq_right h,ite_eq_right h]; ring
  simp only [he,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
    ← Finset.mul_sum,z.property.2,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,mul_one]
  norm_num [C]
  ring

theorem avg_two (h : TI ω) (hu : Expands U) (A : Mat) :
    HasAvg U (fun x => two ω 0 x A A) (push A (push A (joint U ω)) [] []) := by
  simp only [push_apply,List.nil_append,List.cons_append,joint_point h hu]
  have ht (i j : Ind) := coherent h.1 U [(0,i)] j []
  simp only [joint] at ht
  simp only [two,mul_assoc,← Finset.mul_sum]
  exact sum fun i => (sum fun j => (ht i j).mul (A j.1 j.2)).mul (A i.1 i.2)

theorem bragg_eq (h : TI ω) (hu : Expands U) :
    bragg ω = ∑ a : C, ∑ b : C, quadratic (joint U ω) (quad a b) := by
  have ht := (sum fun a => sum fun b => avg_two h hu (quad a b)).re
  simp only [Complex.re_sum] at ht
  have hw := (bragg_limit h).mono_left hu
  simp_rw [avg_square h] at hw
  exact tendsto_nhds_unique hw ht

theorem bragg_law (h : TI ω) (hu : Expands U) (hl : Law (joint U ω) μ) :
    bragg ω = (8/3) * ∫ z, z.val.1 ^ 2 ∂μ := by
  have := hl.1
  have hi (a b : C) : Integrable (fun z => value (quad a b) z ^ 2) μ :=
    ((value_cont _).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [bragg_eq h hu,← integral_const_mul]
  simp_rw [law_quad hl (quad_real _ _),← tensor_value]
  rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => hi a b))]
  exact Finset.sum_congr rfl fun a _ => (integral_finsetSum _ (fun b _ => hi a b)).symm

end Nematic.OrderMean
