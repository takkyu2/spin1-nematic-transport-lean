module

public import Nematic.Contact
public import Nematic.OrderTensor

/-!
# The infinitesimal rotation of a uniaxial density
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Response

open Matrix
open scoped InnerProductSpace

open OrderMean

/-- This real skew matrix is i times the Hermitian generator. -/
def skew (a : C → ℝ) (i j : C) :=
  (if j = i+1 then a (i+2) else 0) - (if j = i+2 then a (i+1) else 0)

theorem skew_swap (a : C → ℝ) (i j : C) : skew a j i = -skew a i j := by
  fin_cases i <;> fin_cases j <;> norm_num [skew,C]

theorem rotation_entry (a : C → ℝ) (i j : C) :
    Complex.I * generator a i j = (skew a i j : ℂ) := by
  fin_cases i <;> fin_cases j <;> norm_num [generator,spin,Fin.sum_univ_three,
    C,skew,Matrix.single_apply,Finset.mul_sum,← mul_assoc,mul_right_comm Complex.I]

theorem cross_eq (a n : C → ℝ) (i : C) :
    ∑ j, skew a j i * n j = cross a n i := by
  fin_cases i <;> norm_num [skew,cross,C,Fin.sum_univ_three] <;> ring

theorem cross_ortho (a n : C → ℝ) : ∑ i, cross a n i * n i = 0 := by
  norm_num [cross,C,Fin.sum_univ_three]
  ring

theorem cross_sq (a n : C → ℝ) :
    ∑ i, (cross a n i)^2 = (∑ i, a i^2) * (∑ i, n i^2) - (∑ i, a i * n i)^2 := by
  norm_num [cross,C,Fin.sum_univ_three]
  ring

def rateUnit (a : C → ℝ) (i : Ind) := turnRate (generator a) (single i.1 i.2 1)

theorem rate_entry (a : C → ℝ) (b c i j : C) :
    rateUnit a (b,c) i j = ↑((if j=c then skew a i b else 0) -
      if i=b then skew a c j else 0) := by
  simp [rateUnit,turnRate,Matrix.mul_apply,Matrix.single_apply,ite_and,ite_mul,
    mul_ite,mul_sub,rotation_entry,apply_ite (Complex.ofReal : ℝ → ℂ)]
  split_ifs <;> first | rfl | solve_by_elim

theorem rate_real (a : C → ℝ) (t : Ind) (i j : C) : (rateUnit a t i j).im = 0 := by
  obtain ⟨b,c⟩ := t
  rw [rate_entry]; simp

def responseAxis (z : Axes) (a : C → ℝ) (b c : C) :=
  z.val.1 * (cross a z.val.2 b * z.val.2 c + z.val.2 b * cross a z.val.2 c)

theorem rate_value (a : C → ℝ) (b c : C) (z : Axes) :
    value (rateUnit a (b,c)) z = responseAxis z a b c := by
  rw [value,Fintype.sum_prod_type]
  simp only [rate_entry,Complex.ofReal_re,sub_mul,Finset.sum_sub_distrib,ite_mul,zero_mul]
  rw [Finset.sum_comm (f:=fun i j => if i = b then skew a c j * mon z [(i,j)] else 0)]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true,mon_one,mul_add,Finset.sum_add_distrib,
    mul_ite,mul_zero,Finset.sum_ite_eq]
  have h (x y : C) :
      ∑ i, skew a i x * (z.val.1 * z.val.2 i * z.val.2 y) =
      z.val.1 * cross a z.val.2 x * z.val.2 y := by
    rw [← cross_eq,Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have g :
      ∑ i, skew a c i * (z.val.1 * z.val.2 b * z.val.2 i) =
      -(z.val.1 * cross a z.val.2 c * z.val.2 b) := by
    rw [← h,← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [skew_swap a i c]; ring
  rw [h,g,responseAxis]
  ring

theorem axis_sq (a : C → ℝ) (z : Axes) :
    ∑ i : Ind, value (rateUnit a i) z ^ 2 = gainAxis a z := by
  let n := z.val.2
  let m := cross a n
  let p := z.val.1
  have hn : ∑ i, n i ^ 2 = 1 := z.property.2
  have hm : ∑ i, m i * n i = 0 := cross_ortho a _
  have he (b c : C) :
      value (rateUnit a (b,c)) z ^ 2 =
        p^2 * (m b^2 * n c^2) + p^2 * (n b^2 * m c^2) +
        2*p^2*((m b * n b) * (m c * n c)) := by
    rw [rate_value,responseAxis]
    unfold m n p; ring
  rw [Fintype.sum_prod_type]
  simp only [he,Finset.sum_add_distrib,← Finset.mul_sum,hm,hn,mul_one,mul_zero,
    add_zero,← Finset.sum_mul]
  change _ = 2*p^2 * ∑ i, m i^2
  ring

end Nematic.Response
