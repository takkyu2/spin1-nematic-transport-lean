module

public import Nematic.CrateBox

/-!
# Trace pairings and the two orientations of a four-index contraction
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Crate

open Radix Finset

open Shape

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] [Shape X] [Shape Y] [Shape Z]


namespace Pack

def mv (a : Pack (X × Y)) (v : Pack Y) : Pack X :=
  let q := a.mm (⟨v.width,v.data⟩ : Pack (Fin 1 × Y))
  ⟨q.width,q.data⟩

theorem mv_eq (a : Pack (X × Y)) (v : Pack Y) (x : X) :
    (a.mv v).get x = ∑ y, a.get (x,y) * v.get y := by
  let q : Pack (Fin 1 × Y) := ⟨v.width,v.data⟩
  have hx : (a.mv v).get x = (a.mm q).get (x,0) := by
    change signed _ _ (pos x) = signed _ _ (pos x + size X * 0)
    rw [mul_zero,add_zero]
    rfl
  rw [hx,mm_eq]
  refine sum_congr rfl fun y _ => congrArg (a.get (x,y) * ·) ?_
  change signed _ _ (0+1*pos y) = _
  rw [one_mul,zero_add]
  rfl

def bilinear (u : Pack X) (a : Pack (X × Y)) (v : Pack Y) := u.dot (a.mv v)

theorem bilinear_eq (u : Pack X) (a : Pack (X × Y)) (v : Pack Y) :
    bilinear u a v = ∑ x, ∑ y, a.get (x,y) * (u.get x * v.get y) := by
  rw [bilinear,dot_eq]
  simp only [mv_eq,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def path (u : Pack X) (a : Pack (X × Y)) (c : Pack (Y × Y)) (b : Pack (Y × X)) (v : Pack X) :=
  bilinear (a.flip.mv u) c (b.mv v)

theorem path_eq (u : Pack X) (a : Pack (X × Y)) (c : Pack (Y × Y)) (b : Pack (Y × X)) (v : Pack X) :
    path u a c b v = ∑ x, ∑ y, ∑ z, ∑ w, a.get (x,y) * b.get (z,w) *
      (u.get x * c.get (y,z) * v.get w) := by
  rw [path,bilinear_eq]
  simp only [mv_eq,flip_eq,sum_mul_sum]
  simp only [mul_sum]
  conv_rhs =>
    rw [sum_comm]
    arg 2; ext y
    rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def plaquette (u : Pack (X × X)) (a b : Pack (X × Y)) (v : Pack (Y × Y)) :=
  (u.mm b.flip).dot (a.mm v.flip)

theorem plaquette_eq (u : Pack (X × X)) (a b : Pack (X × Y)) (v : Pack (Y × Y)) :
    plaquette u a b v = ∑ x, ∑ y, ∑ z, ∑ w, a.get (x,y) * b.get (z,w) *
      (u.get (x,z) * v.get (y,w)) := by
  rw [plaquette,dot_eq,Fintype.sum_prod_type]
  simp only [mm_eq,flip_eq,sum_mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end Pack
end Nematic.Crate
