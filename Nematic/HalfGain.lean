module

public import Nematic.RoomEdges

/-!
# Weighted interactions on each open half-box
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.RP

open Matrix
open scoped ComplexOrder MatrixOrder


open Mirror

variable {I : Type} [Fintype I] {n : ℕ}

theorem link_comm (u : ℝ) {i j : I} (h : i ≠ j) :
    link u (unitOp i) (unitOp j) = link u (unitOp j) (unitOp i) := by
  have he : ∑ a : Ind, unitOp j a.swap * unitOp i a =
      ∑ a : Ind, unitOp j a * unitOp i a.swap :=
    Equiv.sum_comp (Equiv.prodComm C C) (fun a => unitOp j a * unitOp i a.swap)
  simp only [link,channel,Matrix.mul_add,mul_smul_comm,unitOp_commute h,
    Finset.sum_add_distrib,← Finset.smul_sum,he]

theorem link_adj (u : ℝ) {i j : I} (h : i ≠ j) :
    (link u (unitOp i) (unitOp j))ᴴ = link u (unitOp i) (unitOp j) := by
  have he : ∑ a : Ind, unitOp j a.swap * unitOp i a.swap =
      ∑ a : Ind, unitOp j a * unitOp i a :=
    Equiv.sum_comp (Equiv.prodComm C C) (fun a => unitOp j a * unitOp i a)
  conv_rhs => rw [link_comm u h]
  simp only [link,channel,Matrix.mul_add,mul_smul_comm,conjTranspose_sum,conjTranspose_add,
    conjTranspose_smul,star_trivial,conjTranspose_mul,unitOp_adj,Prod.swap_swap,
    Finset.sum_add_distrib,← Finset.smul_sum,he]

def two (u : ℝ) (i j : Half n) :=
  if Adj i.val j.val then (bump n i.val*bump n j.val / 2) • link u (unitOp i) (unitOp j) else 0

theorem irreflexive (x : Cell) : ¬ Adj x x := by simp [Adj,step,Prod.ext_iff]; omega

theorem two_comm (u : ℝ) (i j : Half n) : two u i j = two u j i := by
  by_cases h : i = j
  · subst i; rfl
  rw [two,two,adj_symm,link_comm u h,mul_comm]

def halfGain (u : ℝ) (n : ℕ) : Op (Half n) := ∑ i, ∑ j, two u i j

theorem half_adj (u : ℝ) (n : ℕ) : (halfGain u n)ᴴ = halfGain u n := by
  simp only [halfGain,conjTranspose_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold two
  split
  · rename_i h
    have hn : i ≠ j := fun e => irreflexive i.val (e ▸ h)
    rw [conjTranspose_smul,star_trivial,link_adj u hn]
  exact conjTranspose_zero

def firstMean (Z : Op I) : Op I →ₗ[ℝ] ℝ where
  toFun A := cross Z A 1
  map_add' A B := by simp [cross,Matrix.add_mul]
  map_smul' t A := by simp [cross]

def secondMean (Z : Op I) : Op I →ₗ[ℝ] ℝ where
  toFun A := cross Z 1 A
  map_add' A B := by simp [cross,Matrix.add_mul,Matrix.mul_add]
  map_smul' t A := by simp [cross]

theorem half_mean (u : ℝ) (ψ : Wave (Room n)) (P : Op (Half n) →ₗ[ℝ] ℝ) (f : Half n → Room n)
    (he : ∀ i j a b, prodMean ψ (f i) (f j) a b = P (unitOp i a * unitOp j b))
    (hw : ∀ i, siteWeight n (f i) = bump n i.val)
    (ha : ∀ i j, Adj (place n (f i)) (place n (f j)) ↔ Adj i.val j.val) :
    (∑ i, ∑ j, edgeYield u (place n) (siteWeight n) (pureMoments ψ) (f i) (f j)) =
      P (halfGain u n) := by
  simp only [halfGain,map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [two,edgeYield,hw,ha]
  split
  · simp only [yield_pure,he,link,channel,Matrix.mul_add,mul_smul_comm,map_smul,map_sum,map_add,
      smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum]
    ring
  exact (map_zero P).symm

end Nematic.RP
