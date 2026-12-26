module

public import Nematic.RadixOuter

/-!
# Finite tensor layouts with the first index changing fastest
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Crate

open Radix Finset

class Shape (X : Type) [Fintype X] where
  size : ℕ
  pos : X → ℕ
  lt : ∀ x, pos x < size
  sum : ∀ f : ℕ → ℤ, (∑ i, f (pos i)) = ∑ j ∈ range size, f j

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
open Shape

instance {n : ℕ} : Shape (Fin n) where
  size := n
  pos := Fin.val
  lt := Fin.isLt
  sum f := (Finset.sum_range fun i => f i).symm

variable [Shape X] [Shape Y] [Shape Z]

instance : Shape (X × Y) where
  size := size X * size Y
  pos z := pos z.1 + size X * pos z.2
  lt z := fits (Shape.lt z.1) (Shape.lt z.2)
  sum f := by
    rw [Fintype.sum_prod_type,Finset.sum_comm,rectangle]
    have h (j : Y) := Shape.sum (X:=X) (fun i => f (i + size X * pos j))
    simp only [h]
    exact Shape.sum (X:=Y) (fun j => ∑ i ∈ range (size X), f (i + size X * j))

@[instance_reducible] def shapeOf (f : Z ≃ X) : Shape Z where
  size := size X
  pos i := pos (f i)
  lt i := Shape.lt (f i)
  sum g := (f.sum_comp (fun x => g (pos x))).trans (Shape.sum (X:=X) g)

/-- The raw data have no trusted invariant, even for deliberately malformed inputs. -/
structure Pack (X : Type) where
  width : ℕ
  data : ℕ
  deriving DecidableEq

namespace Pack

def get (u : Pack X) (i : X) : ℤ := signed u.width u.data (pos i)

theorem bound (u : Pack X) (i : X) : |u.get i| ≤ (2:ℤ)^u.width := signed_bound ..

def cast (u : Pack X) (_f : Y → X) : Pack Y := ⟨u.width,u.data⟩

theorem cast_eq (u : Pack X) (f : Y → X) (h : ∀ i, pos (f i) = pos i) (i : Y) :
    (u.cast f).get i = u.get (f i) := by rw [get,get,h]; rfl

end Pack
end Nematic.Crate
