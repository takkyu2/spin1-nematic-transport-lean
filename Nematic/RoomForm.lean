module

public import Nematic.RoomWall

/-!
# The concrete positive form agrees with the pure weighted gap
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.RP

open Matrix
open scoped ComplexOrder MatrixOrder


open Mirror
variable {n : ℕ} {u : ℝ}

def edge (u : ℝ) (ψ : Wave (Room n)) := edgeYield u (place n) (siteWeight n) (pureMoments ψ)

theorem edge_comm (u : ℝ) (ψ : Wave (Room n)) (i j : Room n) : edge u ψ i j = edge u ψ j i := by
  unfold edge edgeYield
  rw [adj_symm,yield_comm u ψ i j,mul_comm (siteWeight n i)]

theorem wall_pay (u : ℝ) (ψ : Wave (Room n)) :
    (∑ r ∈ (gen u n).S, strength u n r * cross ((cut n).pack ψ) (wall n r) (wall n r)) =
      2 * ∑ i : Half n, ∑ j : Half n, edge u ψ (.inl i) (.inr j) := by
  have he (i j : Half n) : edge u ψ (.inl i) (.inr j) =
      if j=i ∧ i.val.1=0 then bump n i.val*bump n j.val*
        yieldAt u (pureMoments ψ) ((cut n).l i) ((cut n).r j)/2 else 0 := by
    change (if Adj i.val (reflect j.val) then bump n i.val * bump n (reflect j.val) * _ / 2 else 0) = _
    rw [adj_cross,bump_invariant]; split_ifs <;> rfl
  have hi : Set.InjOn (fun i : Half n => i.val.2)
      ↑(Finset.univ.filter (fun i : Half n => i.val.1=0)) :=
    fun i h j k e => Subtype.ext (Prod.ext ((Finset.mem_filter.mp h).2.trans
      (Finset.mem_filter.mp k).2.symm) e)
  rw [show (gen u n).S = rows n ×ˢ Finset.univ from rfl,Finset.sum_product,rows,Finset.sum_image hi]
  simp only [he,ite_and,Finset.sum_ite_eq',Finset.mem_univ,ite_true,Finset.sum_filter,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split
  · rename_i h
    rw [show (∑ r : Ind × Bool, _) = _ from row_eval u ψ i h]
    ring
  simp

theorem left_yield (u : ℝ) (ψ : Wave (Room n)) :
    (∑ i : Half n, ∑ j : Half n, edge u ψ (.inl i) (.inl j)) =
      firstMean ((cut n).pack ψ) (halfGain u n) :=
  half_mean u ψ (firstMean ((cut n).pack ψ)) (cut n).l ((cut n).pair_l ψ)
    (fun _ => rfl) (fun _ _ => Iff.rfl)

theorem right_yield (u : ℝ) (ψ : Wave (Room n)) :
    (∑ i : Half n, ∑ j : Half n, edge u ψ (.inr i) (.inr j)) =
      secondMean ((cut n).pack ψ) (halfGain u n) :=
  half_mean u ψ (secondMean ((cut n).pack ψ)) (cut n).r ((cut n).pair_r ψ)
    (fun i => bump_invariant n i.val) (fun i j => adj_reflect i.val j.val)

theorem yields (u : ℝ) (ψ : Wave (Room n)) :
    yieldBound u (place n) (siteWeight n) (pureMoments ψ) =
    firstMean ((cut n).pack ψ) (halfGain u n) + secondMean ((cut n).pack ψ) (halfGain u n) +
     ∑ r ∈ (gen u n).S, strength u n r * cross ((cut n).pack ψ) (wall n r) (wall n r) := by
  have he : (∑ i : Half n, ∑ j : Half n, edge u ψ (.inr i) (.inl j)) =
      ∑ i : Half n, ∑ j : Half n, edge u ψ (.inl i) (.inr j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => edge_comm ..
  rw [yield_edges,wall_pay]
  change (∑ i, ∑ j, edge u ψ i j) = _
  simp only [Fintype.sum_sum_type,Finset.sum_add_distrib]
  rw [left_yield,right_yield,he]
  ring

theorem pack_norm (ψ : Wave (Room n)) :
    mass ψ = hs ((cut n).pack ψ) ((cut n).pack ψ) := by
  rw [(cut n).mass_pack,cross,conjTranspose_one,mul_one,one_mul]; rfl

theorem room_identity (u : ℝ) (ψ : Wave (Room n)) :
    (gen u n).q ((cut n).pack ψ) ((cut n).pack ψ) = price u n * mass ψ -
      yieldBound u (place n) (siteWeight n) (pureMoments ψ) := by
  rw [pack_norm,yields]
  simp only [Generator.q,gen,firstMean,secondMean,LinearMap.coe_mk,AddHom.coe_mk,cross,
    one_mul,conjTranspose_one,mul_one,hs,sandwich]
  ring

theorem gen_good (ht : 0 ≤ 1-2*u) (hu : 0 ≤ u) (n : ℕ) : (gen u n).Good where
  herm := half_adj _ _
  ch := fun i _ => wall_adj _ i
  weights := by
    intro i _
    change 0 ≤ strength u n i
    unfold strength
    split <;> positivity
  nn := by
    intro Z
    let ψ := (cut n).unpack Z
    have he : (cut n).pack ψ = Z := (cut n).pack_unpack _
    rw [← he,room_identity]
    obtain ⟨φ,hφ,h⟩ := pure_normalize ψ
    change 0 ≤ _ - yieldForm u (place n) (siteWeight n) (pureMoments ψ)
    rw [h,map_smul,smul_eq_mul,mul_comm (price u n),← mul_sub]
    exact mul_nonneg (mass_nonneg _) (gap_nonneg ht hu hφ)

end Nematic.RP
