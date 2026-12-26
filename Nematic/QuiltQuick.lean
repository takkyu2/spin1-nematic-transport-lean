module

public import Nematic.QuiltCases
public import Nematic.BatchStack

/-!
# Blocked evaluation of weighted contractions in a four-row state
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Quilt

open Strip

open Crate Crate.Shape Batch

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] [Shape X] [Shape Y] [Shape Z]

def weighted (a : Pack (X × Z)) (c : Pack (Y × Z)) (t : ℕ) (r : ℕ → ℤ) : Pack (X × Y) :=
  let w := a.width+t+c.width+layers (Shape.size Z)+2
  let n := Shape.size X
  let m := Shape.size Y
  ⟨w,Radix.write w w (n*m) <| groupsOf32 (fun j i =>
    stack w n a.width a.data j i * r (32*j+i) *
      Batch.sample (w*n) m c.width c.data j i) (Shape.size Z)⟩

theorem weighted_eq (a : Pack (X × Z)) (c : Pack (Y × Z)) (t : ℕ) (r : ℕ → ℤ) :
    weighted a c t r = a.rows c t r := by
  let w := a.width+t+c.width+layers (Shape.size Z)+2
  have hp : a.width ≤ w := by unfold w; omega
  have hw : 0 < w := by unfold w; omega
  have he : groupsOf32 (fun j i => stack w (Shape.size X) a.width a.data j i * r (32*j+i) *
      Batch.sample (w*Shape.size X) (Shape.size Y) c.width c.data j i) (Shape.size Z) =
      sliced w (Shape.size X) (Shape.size Y) a.width c.width (Shape.size Z) a.data c.data r := by
    apply groupsOf32_eq
    intro j i hi
    rw [stack_eq hw hp _ _ _ hi,Batch.sample_eq _ _ _ _ _ hi]
  exact congrArg (fun t => Pack.mk w (Radix.write w w (Shape.size X * Shape.size Y) t)) he

namespace Bank

variable {D : Type} [Fintype D] [Shape D]

def entries (P : Bank D) (y : Slot) : Pack Slot :=
  weighted (pane P.parts P.T.width y.1) (pane P.parts P.T.width y.2)
    (P.r.width+P.r.width) P.wt

theorem entries_eq (P : Bank D) (y : Slot) : P.entries y = P.face y := by
  rw [entries,weighted_eq,face]

def double (L : Ledger D) (j : Bool) (w : ℕ) (y : Slot) : Pack Slot :=
  stackedMM (pane (ends L j) w y.1) (pane (ends L j) w y.2)

theorem double_eq (L : Ledger D) (j : Bool) (w : ℕ) (y : Slot) :
    double L j w y = long L j w y := by
  rw [double,stackedMM_eq,long]

def halfRow (P : Bank D) (j : Bool) (x : Slot) : Pack (D × D) :=
  (weighted (P.fragment j x.1) (P.fragment j x.2) P.r.width P.wgt).plus (P.bonus x)

theorem halfRow_eq (P : Bank D) (j : Bool) (x : Slot) : P.halfRow j x = P.block j x := by
  rw [halfRow,weighted_eq,block]

end Bank
end Nematic.Quilt
