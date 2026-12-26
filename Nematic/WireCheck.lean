module

public import Nematic.WireTrace

/-!
# Exact reduction receipts for translated and reflected colour diagrams
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Diagram


/-- Reverse a word as well as its arrows. -/
def dagger (w : Wires) := w.reverse.map fun z => (z.1,z.2.2,z.2.1)

@[simp] theorem dagger_colours (p : Paint) (w : Wires) :
    colours p (dagger w) = adjW (colours p w) := by
  simp [colours,dagger,adjW,flipW,List.map_reverse,Function.comp_def]

structure Motion where
  turn : Bool
  horiz : Bool
  vert : Bool
  offset : Cell

def Motion.apply (g : Motion) (x : Cell) :=
  g.offset + PointGroup.move g.turn g.horiz g.vert x

def encode (x : Cell) : ℕ := x.1.toNat + 64*x.2.toNat

def Motion.rename (g : Motion) (w : Wires) :=
  w.map fun z => (encode (g.apply (site z.1)), z.2)

def Motion.safe (g : Motion) (w : Wires) :=
  w.all fun z => site (encode (g.apply (site z.1))) == g.apply (site z.1)

variable {ω : State}

theorem dagger_spec (h : Local ω) (n : ℕ) (w : Wires) :
    value ω n (dagger w) = value ω n w := by
  unfold value
  simp only [dagger_colours,h.conj,Complex.conj_re]

theorem motion_spec (ht : TI ω) (hs : PointGroup.Symmetric ω) (n : ℕ) (g : Motion)
    (w : Wires) (ha : g.safe w = true) :
    value ω n (g.rename w) = value ω n w := by
  have he (p : Paint) : colours p (g.rename w) = relabel g.apply (colours p w) := by
    simp only [colours,Motion.rename,relabel,List.map_map]
    apply List.map_congr_left
    intro z hz
    simp only [Function.comp_apply,Prod.mk.injEq, and_true]
    exact eq_of_beq (List.all_eq_true.mp ha _ hz)
  unfold value
  apply run_congr
  intro x
  rw [he,show g.apply = (g.offset+·) ∘ PointGroup.move g.turn g.horiz g.vert from rfl,
    ← relabel_comp,ht.2]
  exact congrArg Complex.re (congrFun (hs.act g.turn g.horiz g.vert) _)

structure Drawing where
  n : ℕ
  arrows : Wires
deriving DecidableEq

def expect (ω : State) (a : Drawing) := value ω a.n a.arrows

def norm (a : Drawing) : Drawing :=
  let b := simplify a.n a.arrows
  ⟨b.count,b.word⟩

theorem norm_spec (h : Local ω) (a : Drawing) :
    expect ω (norm a) = expect ω a := by
  simpa [norm,expect,moveLegs] using (simplify_spec h a.n a.arrows []).symm

/-- Contraction does not use positivity of any supplied matrix.
All label permutations are compositions of literal transpositions. -/
structure Receipt where
  keep : ℕ
  swaps : List (ℕ × ℕ)
  adj : Bool
  act : Motion

def check (a : Drawing) (r : Receipt) : Option (ℕ × Drawing) :=
  let b := norm a
  if r.keep ≤ b.n then
    match closeAll (b.n-r.keep) r.keep (rewire b.n r.swaps b.arrows) with
    | none => none
    | some (d,w) =>
      let u := if r.adj then dagger w else w
      if r.act.safe u then some (d,norm ⟨r.keep,r.act.rename u⟩) else none
  else none

theorem check_spec (ht : TI ω) (hs : PointGroup.Symmetric ω) (a : Drawing) (r : Receipt)
    {d : ℕ} {v : Drawing} (hh : check a r = some (d,v)) :
    expect ω a = d * expect ω v := by
  generalize hb : norm a = b
  have h := ht.1
  rw [← norm_spec h a,hb]
  unfold check at hh
  simp only [hb] at hh
  split at hh
  next hn =>
    split at hh
    next => contradiction
    next k w he =>
      generalize hu : (if r.adj then dagger w else w) = u at hh
      split at hh
      next ha =>
        simp only [Option.some.injEq,Prod.mk.injEq] at hh
        rcases hh with ⟨rfl,rfl⟩
        rw [norm_spec h]
        have hr := closeAll_spec h _ _ _ _ _ he
        rw [Nat.add_sub_of_le hn,rewire_spec] at hr
        unfold expect
        rw [motion_spec ht hs _ _ _ ha,hr,← hu]
        split <;> simp [dagger_spec h]
      next => contradiction
  next => contradiction

def ident : Motion := ⟨false,false,false,0⟩

/-- Check the factor of three in the square of the unnormalised singlet. -/
example : check ⟨4,[(0,0,1),(1,0,1),(0,2,3),(1,2,3)]⟩
    ⟨2,[(2,1)],false,ident⟩ = some (3,⟨2,[(0,0,1),(1,0,1)]⟩) := by decide +kernel

end Nematic.Diagram
