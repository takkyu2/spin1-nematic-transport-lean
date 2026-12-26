module

public import Nematic.CrateSum

/-!
# Checked tables of arbitrary bounded integer functions
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Crate

open Radix Finset

open Shape

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] [Shape X] [Shape Y] [Shape Z]


@[instance_reducible] def pickOf [Pick X] {W : Type} [Fintype W] (f : W ≃ X) :
    @Pick W _ (shapeOf f) := by
  letI : Shape W := shapeOf f
  refine ⟨fun i => f.symm (atIndex i),fun y => ?_⟩
  change f.symm (atIndex (pos (f y))) = y
  rw [Pick.section_eq,f.symm_apply_apply]

theorem loop_decide [Pick X] {P : X → Prop} [DecidablePred P]
    (h : loop (fun x => decide (P x)) = true) (x : X) : P x := of_decide_eq_true (loop_eq h x)

namespace Pack
variable [Pick X]

def bounded (u : Pack X) (f : X → ℤ) : Bool :=
  loop (fun x => u.get x == f x)

theorem bounded_eq {u : Pack X} {f : X → ℤ} (h : u.bounded f = true) (x : X) :
    u.get x = f x := eq_of_beq (loop_eq h x)

def uniform (w : ℕ) (f : X → Pack Y) :=
  loop (fun x => (f x).width == w)

def bind (w : ℕ) (f : X → Pack Y) : Pack (Y × X) :=
  tab w (fun i => (f (atIndex i)).data)

theorem bind_eq {w : ℕ} {f : X → Pack Y} (h : uniform w f = true) (y : Y) (x : X) :
    (bind w f).get (y,x) = (f x).get y := by
  have hw : (f x).width = w := eq_of_beq (loop_eq h x)
  rw [bind,tab_eq,Pick.section_eq,get,hw]

def check (u : Pack (Y × X)) (f : X → Pack Y) :=
  loop (fun x => (u.column x).same (f x))

theorem check_eq {u : Pack (Y × X)} {f : X → Pack Y} (h : u.check f = true)
    (y : Y) (x : X) : u.get (y,x) = (f x).get y := by
  rw [← column_eq]
  exact same_spec (loop_eq h x) _

end Pack
end Nematic.Crate
