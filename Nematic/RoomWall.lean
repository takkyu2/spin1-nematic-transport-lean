module

public import Nematic.HalfGain

/-!
# Decomposition of the crossing interaction into signed matrix units
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.RP

open Matrix
open scoped ComplexOrder MatrixOrder


open Mirror

variable {n : ℕ}

def entry (n : ℕ) (x : Cell) (a : Ind) : Op (Half n) :=
  if h : x ∈ region n then unitOp ⟨x,h⟩ a else 0

theorem entry_at (i : Half n) (a : Ind) : entry n i.val a = unitOp i a := by
  rw [entry,dite_eq_left i.property]

theorem entry_adj (n : ℕ) (x : Cell) (a : Ind) : (entry n x a)ᴴ = entry n x a.swap := by
  unfold entry
  split
  · exact unitOp_adj _ _
  exact conjTranspose_zero

theorem entry_comm (n : ℕ) {x y : Cell} (h : x ≠ y) (a b : Ind) :
    Commute (entry n x a) (entry n y b) := by
  unfold entry
  split <;> split
  · exact unitOp_commute (fun he => h (congrArg Subtype.val he)) a b
  all_goals simp [Commute,SemiconjBy]

abbrev Row := ℤ × Ind × Bool
def rows (n : ℕ) : Finset ℤ :=
  (Finset.univ.filter (fun i : Half n => i.val.1=0)).image (fun i => i.val.2)

def wall (n : ℕ) (r : Row) :=
  if r.2.2 then entry n (0,r.1) r.2.1 + entry n (0,r.1) r.2.1.swap
  else entry n (0,r.1) r.2.1 - entry n (0,r.1) r.2.1.swap
def strength (u : ℝ) (n : ℕ) (r : Row) :=
  (bump n (0,r.1))^2/4 * (if r.2.2 then 1 else 1-2*u)

def gen (u : ℝ) (n : ℕ) : Generator (Config (Half n)) Row where
  a := price u n
  H := halfGain u n
  w := strength u n
  C := wall n
  S := rows n ×ˢ Finset.univ

theorem wall_adj (n : ℕ) (r : Row) :
    (wall n r)ᴴ = wall n r ∨ (wall n r)ᴴ = -wall n r := by
  unfold wall
  split
  · left; rw [conjTranspose_add,entry_adj,entry_adj,Prod.swap_swap,add_comm]
  right; rw [conjTranspose_sub,entry_adj,entry_adj,Prod.swap_swap,neg_sub]

def rowPay (u : ℝ) (n : ℕ) (Z : Op (Half n)) (z : ℤ) :=
  ∑ r : Ind × Bool, strength u n (z,r) * cross Z (wall n (z,r)) (wall n (z,r))

theorem row_id {I : Type} [Fintype I] (Z : M I) (A : Ind → M I) (u t : ℝ) :
    (∑ a, ((t^2/4 * 1) * cross Z (A a+A a.swap) (A a+A a.swap) +
      (t^2/4 * (1-2*u)) * cross Z (A a-A a.swap) (A a-A a.swap))) =
    t^2 * ((1-u) * (∑ a, cross Z (A a) (A a)) + u * ∑ a, cross Z (A a) (A a.swap)) := by
  have h (B C : M I) : cross Z (B+C) (B+C) =
      cross Z B B + cross Z B C + cross Z C B + cross Z C C := by
    simp [cross,Matrix.mul_add,Matrix.add_mul]
    ring
  have k (B C : M I) : cross Z (B-C) (B-C) =
      cross Z B B - cross Z B C - cross Z C B + cross Z C C := by
    simp [cross,Matrix.mul_sub,Matrix.sub_mul]
    ring
  have he : ∑ a : Ind, cross Z (A a.swap) (A a) = ∑ a : Ind, cross Z (A a) (A a.swap) :=
    sum_swap (fun a => cross Z (A a) (A a.swap))
  simp only [h,k,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,
    he,sum_swap (fun a => cross Z (A a) (A a))]
  ring

theorem row_eval (u : ℝ) (ψ : Wave (Room n)) (i : Half n) (h : i.val.1 = 0) :
    rowPay u n ((cut n).pack ψ) i.val.2 =
    bump n i.val ^ 2 * yieldAt u (pureMoments ψ) ((cut n).l i) ((cut n).r i) := by
  have hi : ((0,i.val.2) : Cell) = i.val := Prod.ext h.symm rfl
  rw [rowPay,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,strength,wall,hi,entry_at,
    Bool.false_eq_true,ite_false,ite_true,yield_pure,(cut n).both]
  exact row_id _ (unitOp i) _ _

end Nematic.RP
