module

public import Nematic.LoopPaths
public import Nematic.Panel

/-!
# Loop transfer matrices from the microscopic bilinear-biquadratic Hamiltonian
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Loops

open Matrix

variable {X : Type} [Fintype X] {E : Bonds X}

theorem unit_entry_pair {x y : X} (h : x ≠ y) (a b c d : C) (σ τ : Config X) :
    (unitOp x (a,c) * unitOp y (b,d)) σ τ =
      if (σ x = a ∧ σ y = b) ∧ (τ x = c ∧ τ y = d) ∧
        (∀ z, z ≠ x → z ≠ y → σ z = τ z) then 1 else 0 := by
  have hs := edge_site (pairEmb h) a b c d
  simp only [pairEmb_true,pairEmb_false] at hs
  rw [hs,embedded_entry]
  have hn (z : X) : z ∉ Set.range (pairEmb h) ↔ z ≠ x ∧ z ≠ y := by
    simp [eq_comm]
  simp only [patch_iff,match_domino,pairEmb_false,pairEmb_true,hn,and_imp]

theorem vertex_exchange (h : Simple E) (e : E) :
    vertex (e,true) = swapOp e.val.1 e.val.2 := by
  ext σ τ
  have hn := (h _ e.property).1
  simp only [vertex,of_apply,joinOK,left,right,ite_true,swapOp,Matrix.sum_apply,unit_entry_pair hn]
  rw [Finset.sum_eq_single (σ e.val.1)]
  · rw [Finset.sum_eq_single (σ e.val.2)]
    · split_ifs <;> first | rfl | grind
    · intro b _ hb
      simp [Ne.symm hb]
    simp
  · intro a _ ha
    simp [Ne.symm ha]
  simp

theorem vertex_bar (h : Simple E) (e : E) :
    vertex (e,false) = pairOp e.val.1 e.val.2 := by
  ext σ τ
  have hn := (h _ e.property).1
  simp only [vertex,of_apply,joinOK,left,right,Bool.false_eq_true,ite_false,pairOp,Matrix.sum_apply,
    unit_entry_pair hn]
  rw [Finset.sum_eq_single (σ e.val.1)]
  · rw [Finset.sum_eq_single (τ e.val.1)]
    · split_ifs <;> first | rfl | grind
    · intro b _ hb
      simp [Ne.symm hb]
    simp
  · intro a _ ha
    simp [Ne.symm ha]
  simp

theorem drive_eq (h : Simple E) (J K : ℝ) :
    drive J K E = -hamiltonian J K E - (E.card : ℂ) • (K:ℂ) • (1 : Op X) := by
  have he (e : E) :
      (∑ b, (intensity J K (e,b) : ℂ) • vertex (e,b)) =
        -((J:ℂ) • dotSpin e.val.1 e.val.2 - (K:ℂ) • (dotSpin e.val.1 e.val.2)^2)
          - (K:ℂ) • (1 : Op X) := by
    rw [Fintype.sum_bool,vertex_exchange h,vertex_bar h,dot_sq (h _ e.property).1,dot_eq]
    simp only [intensity,Bool.false_eq_true,ite_false,ite_true,Complex.ofReal_neg,
      Complex.ofReal_add,neg_smul,add_smul,smul_sub,smul_add]
    abel
  rw [drive,Fintype.sum_prod_type]
  simp only [he,Finset.sum_sub_distrib,Finset.sum_neg_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_coe]
  rw [← Nat.cast_smul_eq_nsmul ℂ]
  rw [hamiltonian,← Finset.sum_attach E (fun e => (J:ℂ) • dotSpin e.1 e.2 - (K:ℂ) • (dotSpin e.1 e.2)^2)]
  rw [← Finset.sum_sub_distrib]
  rfl

theorem drive_power (E : Bonds X) (J K : ℝ) (n : ℕ) :
    drive J K E ^ n = ∑ w : History E n, (productRate J K w : ℂ) • chain w := by
  induction n with
  | zero => simp [chain,productRate]
  | succ n ih =>
    rw [pow_succ',ih,← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Event E)),
      Fintype.sum_prod_type]
    rw [drive,Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [Fin.consEquiv_apply,productRate,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,
      Complex.ofReal_mul,chain,List.ofFn_succ,List.prod_cons,Matrix.smul_mul,Matrix.mul_smul,
      smul_smul]
    rw [mul_comm]

end Nematic.Loops
