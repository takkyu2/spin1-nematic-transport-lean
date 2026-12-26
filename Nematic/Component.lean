module

public import Nematic.InvariantPair
public import Nematic.Bragg

/-!
# Normalized quadrupolar components carry equal intensity
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic

namespace Components

theorem quad_test (a b : C) : Quadrupolar (quad a b) := by
  refine ⟨quad_real a b,?_,?_⟩
  · intro i j
    rw [quad_formula]
    simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,
      Matrix.single_apply,Complex.sub_re]
    simp only [eq_comm (a:=j) (b:=i),and_comm (a:=a=j),and_comm (a:=b=j)]
    ring
  fin_cases a <;> fin_cases b <;>
    norm_num [quad_formula,C,Fin.sum_univ_three,Matrix.single_apply,
      Matrix.one_apply,smul_eq_mul]

variable {ω : State} {A B : Mat} {f : RankFour}

theorem row (h : Fixed f) (hb : Quadrupolar B) (a b : C) :
    (∑ k, ∑ l, (B k l).re * f a b k l) =
      (B a b).re * (f 0 1 0 1 + f 0 1 1 0) := by
  have he (k l : C) : (B k l).re * f a b k l =
      (if k=l then (B k k).re * (if a=b then f 0 0 1 1 else 0) else 0) +
      (if b=l then if a=k then (B a b).re * f 0 1 0 1 else 0 else 0) +
      (if a=l then if b=k then (B b a).re * f 0 1 1 0 else 0 else 0) := by
    rw [h.expand a b k l]
    unfold coeff
    simp only [mul_add,mul_ite,mul_zero]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_ <;>
      split_ifs <;> subst_vars <;> rfl
  simp only [he,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
    ← Finset.sum_mul,hb.2.2,zero_mul,zero_add]
  rw [hb.2.1 b a,mul_add]

theorem contract (hi : OrderMean.Isotropic ω) (ha : Quadrupolar A) (hb : Quadrupolar B)
    (x y : Cell) :
    (two ω x y A B).re = quadOverlap A B * (pair ω x y 0 1 0 1 + pair ω x y 0 1 1 0) := by
  simp only [two,quadOverlap,Complex.re_sum,Fintype.sum_prod_type,Complex.mul_re,Complex.mul_im,
    ha.1,hb.1,zero_mul,mul_zero,sub_zero,add_zero,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [mul_assoc,← Finset.mul_sum]
  rw [← row (fixed hi x y) hb i j]
  rfl

theorem identify (hi : OrderMean.Isotropic ω) (ha : Quadrupolar A) (hb : Quadrupolar B)
    (x y : Cell) : (two ω x y A B).re = tensor ω x y / 20 * quadOverlap A B := by
  have he (a b) : quadOverlap (quad a b) (quad a b) = rSize (quad a b) := by
    simp only [rSize,quadOverlap,sq]
  rw [contract hi ha hb]
  simp only [tensor,fun a b => contract hi (quad_test a b) (quad_test a b) x y,
    he,← Finset.sum_mul,frame_size]
  ring

theorem component_intensity : ComponentIntensity := by
  intro ω ht hi A B ha hb
  refine ⟨identify hi ha hb,?_⟩
  have h := ((bragg_limit ht).div_const 20).mul_const (quadOverlap A B)
  refine h.congr (fun L => ?_)
  simp only [window,fun x y => identify hi ha hb x y,← Finset.sum_mul,
    ← Finset.sum_div]
  ring

end Components

end Nematic
