module

public import Nematic.ChainForce
public import Nematic.WireStar
public import Nematic.BatchCash
public import Nematic.BatchKey

/-!
# Reading individual commutators as coloured diagrams
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Diagram


open Stencil Batch

def next (b : Bool) (x y : ℕ) (a : Drawing) : Drawing :=
  ⟨2+a.n, (x,0,1)::(y,if b then (0,1) else (1,0))::moveLegs (2+·) a.arrows⟩

def drawChain : Chain ℕ → Drawing
  | [] => Diagram.empty
  | (b,x,y)::w => next b x y (drawChain w)

theorem next_eq (ω : State) (b : Bool) (x y : ℕ) (a : Drawing) :
    expect ω (next b x y a) =
      ∑ i, ∑ j, expect (fun w => ω ((site x,i,j)::(site y,second b i j)::w)) a := by
  unfold expect next value
  dsimp only
  rw [run_split]
  refine Eq.trans ?_ (run_two (fun i j => run a.n (fun p =>
    (ω ((site x,i,j)::(site y,second b i j)::colours p a.arrows)).re)))
  apply run_congr
  intro p
  apply run_congr
  intro q
  have he : glue 2 (fill p) (fill q) ∘ (2+·) = fill q := by
    funext u; simp [glue]; omega
  cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true,colours_cons,colours_move,he] <;> rfl

theorem draw_eq (ω : State) (w : Chain ℕ) :
    expect ω (drawChain w) = (Stencil.read ω (rename site w)).re := by
  induction w generalizing ω with
  | nil => simp [drawChain,Diagram.empty,expect,value,colours,Stencil.read,rename]
  | cons e w ih =>
    rcases e with ⟨b,x,y⟩
    rw [drawChain,next_eq]
    change _ = (Stencil.read ω ((b,site x,site y)::rename site w)).re
    simp only [ih,Stencil.read,Complex.re_sum]

variable {ω : State} {v : ℕ → ℝ} {k : ℕ}

structure Check where
  m : ℕ
  key : ℕ
  how : Receipt

def Check.ok (c : Check) (k : ℕ) (w : Chain ℕ) :=
  decide (c.key%65536 < 32768 ∧ check (drawChain w) c.how = some (c.m,decode k c.key))

def Check.entry (c : Check) (z : ℤ) := (c.key,z*(c.m:ℤ))

theorem Check.eq (ht : TI ω) (hs : PointGroup.Symmetric ω) (hv : Reads ω k v)
    {c : Check} {w : Chain ℕ} (h : c.ok k w = true) (z : ℤ) :
    ((c.entry z).2:ℝ) * v (c.entry z).1 = z * (Stencil.read ω (rename site w)).re := by
  simp only [ok,decide_eq_true_eq] at h
  rw [← draw_eq,check_spec ht hs _ _ h.2]
  simp [entry,hv c.key h.1,mul_assoc]

end Nematic.Diagram
