module

public import Nematic.RoomSelection
public import Nematic.MirrorTest

/-!
# Accounting for undirected nearest neighbours in the cut rectangle
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.RP

open Matrix
open scoped ComplexOrder MatrixOrder


open Mirror
variable {X : Type} [Fintype X] {n : ℕ}

theorem yield_pure (u : ℝ) (ψ : Wave X) (x y : X) :
    yieldAt u (pureMoments ψ) x y =
    (1-u) * (∑ a, prodMean ψ x y a a) + u * ∑ a, prodMean ψ x y a a.swap := by
  have he (a b : Ind) : pureMoments ψ [(x,a),(y,b)] = ev ψ (unitOp x a * unitOp y b) := by
    simp [pureMoments,wordOp]
  simp only [yieldAt,gain,he,prodMean,Fintype.sum_prod_type,
    Prod.swap_prod_mk,Finset.sum_add_distrib,← Finset.mul_sum]
  ring

theorem yield_comm (u : ℝ) (ψ : Wave X) (x y : X) :
    yieldAt u (pureMoments ψ) x y = yieldAt u (pureMoments ψ) y x := by
  have he (a b : Ind) : prodMean ψ y x a b = prodMean ψ x y b.swap a.swap :=
    prod_swap ψ x y b.swap a.swap
  simp only [yield_pure,he,Prod.swap_swap,sum_swap (fun a => prodMean ψ x y a a)]

def Adj (x y : Cell) :=
  y=x+step false ∨ y=x-step false ∨ y=x+step true ∨ y=x-step true

theorem adj_symm (x y : Cell) : Adj x y ↔ Adj y x := by
  simp [Adj,step,Prod.ext_iff]; omega

theorem adj_reflect (x y : Cell) : Adj (reflect x) (reflect y) ↔ Adj x y := by
  simp [Adj,step,reflect,Prod.ext_iff]; omega

theorem adj_cross (i j : Half n) :
    Adj i.val (reflect j.val) ↔ j=i ∧ i.val.1=0 := by
  have hi := half_side i
  have hj := half_side j
  have hh (x y : Cell) (hx : 0 ≤ x.1) (hy : 0 ≤ y.1) :
      Adj x (reflect y) ↔ y=x ∧ x.1=0 := by
    simp [Adj,step,reflect,Prod.ext_iff]; omega
  rw [Subtype.ext_iff (a1:=j) (a2:=i)]
  exact hh _ _ hi hj

theorem adj_split (x y : Cell) (a : ℝ) :
    (if Adj x y then a/2 else 0) =
    (∑ b : Bool, if y=x+step b then a else 0)/2 +
    (∑ b : Bool, if x=y+step b then a else 0)/2 := by
  simp only [Adj,Fintype.sum_bool,step,ite_true,Bool.false_eq_true,ite_false,Prod.ext_iff,
    Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub]
  split_ifs <;> first | ring1 | omega

def edgeYield (u : ℝ) (p : X → Cell) (f : X → ℝ) (m : Table X) (x y : X) :=
  if Adj (p x) (p y) then f x * f y * yieldAt u m x y / 2 else 0

theorem yield_edges (u : ℝ) (p : X → Cell) (f : X → ℝ) (ψ : Wave X) :
    yieldBound u p f (pureMoments ψ) = ∑ x, ∑ y, edgeYield u p f (pureMoments ψ) x y := by
  let F (x y : X) := ∑ b, if p y=p x+step b then f x*f y*yieldAt u (pureMoments ψ) x y else 0
  have he (x y : X) : edgeYield u p f (pureMoments ψ) x y = F x y/2 + F y x/2 := by
    unfold edgeYield F
    rw [adj_split,yield_comm u ψ y x,mul_comm (f y) (f x)]
  have hf : yieldBound u p f (pureMoments ψ) = ∑ x, ∑ y, F x y := by
    unfold yieldBound F
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  simp only [he,hf,Finset.sum_add_distrib,← Finset.sum_div]
  rw [show (∑ x, ∑ y, F y x) = ∑ x, ∑ y, F x y from Finset.sum_comm]
  ring

end Nematic.RP
