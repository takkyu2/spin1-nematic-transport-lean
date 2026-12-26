module

public import Nematic.ClearAxis

/-!
# Off-diagonal real probes have operator norm at most one
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Velocity

open NormedSpace
open scoped Matrix.Norms.L2Operator

open Response Patch Matrix

variable {D F G : Domain} {J : ℝ} {ω : State} {A : Mat} {n L k r : ℕ} {T : ℝ}

variable {a b : C}

theorem local_cross (D : Domain) (x : Cell) (a b : C) :
    localOp D x (cross a b) = site D x (a,b) + site D x (b,a) := by
  simp [localOp,cross,Fintype.sum_prod_type,Matrix.single_apply,ite_and,add_smul,ite_smul,
    Finset.sum_add_distrib]

theorem cross_norm (hab : a ≠ b) (D : Domain) (x : Cell) :
    ‖localOp D x (cross a b)‖ ≤ 1 := by
  rw [local_cross]
  by_cases hx : x ∈ region D
  · let y : Space D := ⟨x,hx⟩
    rw [site_eq (D:=D) y,site_eq (D:=D) y]
    let X := unitOp y (a,b) + unitOp y (b,a)
    let P := unitOp y (a,a) + unitOp y (b,b)
    have h1 : star X * X = P := by
      simp [X,P,Matrix.star_eq_conjTranspose,unitOp_adj,add_mul,mul_add,units_mul,hab,hab.symm,
        add_comm]
    have h2 : star P * P = P := by
      simp [P,Matrix.star_eq_conjTranspose,unitOp_adj,add_mul,mul_add,units_mul,hab,hab.symm]
    have hx' := CStarRing.norm_star_mul_self (x:=X)
    have hp := CStarRing.norm_star_mul_self (x:=P)
    rw [h1] at hx'
    rw [h2] at hp
    change ‖X‖ ≤ _
    nlinarith only [hx',hp,sq_nonneg (‖P‖-1),sq_nonneg (‖X‖-1)]
  simp [site,hx]

theorem cross_probe (hab : a ≠ b) : Probe (cross a b) := by
  refine ⟨?_,?_,?_,?_,cross_norm hab⟩
  · intro i j
    simp [cross,Matrix.single_apply,apply_ite Complex.im]
  · simp [cross,add_comm]
  · have he (i : Ind) : ((cross a b) i.1 i.2).re ^ 2 =
        (if i = (a,b) then 1 else 0) + (if i = (b,a) then 1 else 0) := by
      simp only [cross,Matrix.add_apply,single_apply,Prod.ext_iff]
      split_ifs <;> norm_num <;> grind
    norm_num [rSize,he,Finset.sum_add_distrib]
  have he (i : Ind) : ‖cross a b i.1 i.2‖ =
      (if i = (a,b) then 1 else 0) + (if i = (b,a) then 1 else 0) := by
    simp only [cross,Matrix.add_apply,single_apply,Prod.ext_iff]
    split_ifs <;> norm_num <;> grind
  norm_num [scale,he,Finset.sum_add_distrib]

end Nematic.Velocity
