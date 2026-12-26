module

public import Nematic.CrateBox
public import Nematic.QuiltTrial

/-!
# Spin and half-column layouts and signed diagonal-dominance tests
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Quilt

open Strip

open Crate Crate.Shape


def halfAxes : Half ≃ C × C where
  toFun z := (z false,z true)
  invFun z a := if a then z.2 else z.1
  left_inv z := by funext a; cases a <;> rfl
  right_inv _ := rfl

instance : Shape Half := shapeOf halfAxes
instance : Pick Half := pickOf halfAxes
instance : Shape Column := shapeOf (sides Bool Bool)
instance : Pick Column := pickOf (sides Bool Bool)

theorem colindex (s t : Half) : pos (Strip.join s t) = pos s + 9 * pos t := rfl

theorem entry_pos (s t : Half) :
    pos (Strip.join s t) = pos (s,t) := rfl

theorem half_count : Shape.size Half = 9 := rfl
theorem col_count : Shape.size Column = 81 := rfl

variable {D : Type} [Fintype D] [Shape D] [Pick D]

def twice (u : Pack (D × D)) : Bool :=
  u.data == u.flip.data

omit [Pick D] in
theorem twice_eq {u : Pack (D × D)} (ht : twice u = true) (x y : D) :
    u.get (x,y) = u.get (y,x) := by
  have he : u.data = u.flip.data := eq_of_beq ht
  rw [← u.flip_eq y x]
  exact congrArg (fun z => Radix.signed u.width z (pos (x,y))) he

def dom (u : Pack (D × D)) : Bool :=
  twice u && loop (fun i => decide (total (fun j => |u.get (j,i)|) ≤ 2 * u.get (i,i)))

theorem dom_spec {u : Pack (D × D)} (hu : dom u = true) :
    Admissible (fun a b => u.get (a,b)) := by
  rw [dom,Bool.and_eq_true] at hu
  refine ⟨twice_eq hu.1,fun i => ?_⟩
  have hc := of_decide_eq_true (loop_eq hu.2 i)
  rw [total_eq] at hc
  exact le_trans (le_of_eq (Finset.sum_congr rfl fun j _ =>
    congrArg abs (twice_eq hu.1 i j))) hc

end Nematic.Quilt
