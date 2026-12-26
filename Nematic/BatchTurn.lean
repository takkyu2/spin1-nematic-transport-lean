module

public import Nematic.BatchBlend

/-!
# Turning both planar channels with the same diagram
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Batch

open Radix
open Diagram
open Crate Crate.Shape Diagram.Square Finset


variable {n d e w b p r k : ℕ} {u : Heights}

def circular (g : G) (x : Data n) :=
  let a := x.bits 0 4
  let b := x.bits 6 4
  let c := if g.2.1 then (Data.num _ 24).sub a else a.plus (Data.num _ 8)
  let z := if g.2.2 then (Data.num _ 24).sub b else b.plus (Data.num _ 8)
  if g.1 then z.plus (c.up 6) else c.plus (z.up 6)

theorem circular_eq (g : G) (x : Data n) (i : Fin n) :
    (circular g x).atRow i = lay g (x.atRow i) := by
  have hv : ((x.bits 6 4).atRow i) = x.atRow i / 64 % 16 := Data.at_bits i x (by decide)
  have hx : ((x.bits 0 4).atRow i) = x.atRow i % 16 := by
    rw [Data.at_bits _ _ (by decide),pow_zero,Nat.div_one]; rfl
  rcases g with ⟨(_|_),(_|_),(_|_)⟩ <;>
    simp only [circular,Data.at_plus,Data.at_up i _ 6 (by decide),hv,hx,Data.at_sub,
      Data.at_num,lay,Bool.false_eq_true,ite_false,ite_true] <;> norm_num <;> omega

def rotateInput (g : G) (a : Input n) : Input n :=
  ⟨a.size,a.word.map fun z => {z with a := circular g z.a}⟩

theorem rotated (g : G) (a : Input n) (i : Fin n) :
    (rotateInput g a).atRow i = Square.act g (a.atRow i) := by
  have he (w : List (Edge n)) :
      read i (w.map fun z => {z with a := circular g z.a}) =
        (read i w).map fun x => (lay g x.1,x.2) := by
    induction w with
    | nil => rfl
    | cons z w ih =>
      by_cases h : z.on.atRow i <;> simp [Edge.part,h,Edge.item,circular_eq,ih]
  simp only [Input.atRow,rotateInput,Square.act,he]

abbrev Idx (d : ℕ) := Fin (2^d)
abbrev Rect (d e : ℕ) := Idx d × Idx e

structure Sheet (u : Heights) (d : ℕ) where
  a : Input (2^d)
  line : ∀ s, Pack (Idx d × Fin (u.line s))
  plane : Bool → Pack (Idx d × Fin u.plane)

def Sheet.view (a : Sheet u d) : Chart u (Idx d) := ⟨a.a.atRow,fun i =>
  ⟨fun s z => (a.line s).get (i,z), fun j z => (a.plane j).get (i,z)⟩⟩

structure Table8 (d e : ℕ) where
  line : Sign → Pack (Rect d e)
  plane : Bool → Bool → Pack (Rect d e)

def Table8.Correct (q : Table8 d e) (a : Sheet u d) (c : Sheet u e) :=
  (∀ s, (q.line s).same ((a.line s).mm (c.line s)) = true) ∧
  (∀ i j, (q.plane i j).same ((a.plane i).mm (c.plane j)) = true)

def Table8.face (q : Table8 d e) (g : G) : Six (Rect d e) :=
  ⟨q.line,fun i => q.plane i (Square.perm g i)⟩

theorem Table8.get {q : Table8 d e} {a : Sheet u d} {c : Sheet u e}
    (h : q.Correct a c) (g : G) (i : Idx d) (j : Idx e) :
    (q.face g).item g (i.val+2^d*j.val) = price (a.view.ray i) (c.view.ray j) g := by
  rw [Six.item,six_eq,price]
  refine congrArg₂ (· + ·) (sum_congr rfl fun s _ => ?_) (sum_congr rfl fun l _ => ?_)
  · congr 1
    change (q.line s).get (i,j) = _
    rw [Pack.same_spec (h.1 s),Pack.mm_eq]
    rfl
  · congr 1
    change (q.plane l (Square.perm g l)).get (i,j) = _
    rw [Pack.same_spec (h.2 l (Square.perm g l)),Pack.mm_eq]
    rfl

end Nematic.Batch
