module

public import Nematic.BatchData
public import Nematic.WireCheck

/-!
# Rowwise reduction of ordered lists of matrix units
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Batch

open Radix
open Diagram

/-- Inactive entries provide arbitrary padding within a row. -/
structure Edge (n : ℕ) where
  on : Flag n
  a : Data n
  r : Data n
  c : Data n

variable {n : ℕ}

def Edge.item (i : Fin n) (z : Edge n) : Wire := (z.a.atRow i, z.r.atRow i, z.c.atRow i)
def Edge.part (i : Fin n) (z : Edge n) : Wires := if z.on.atRow i then [z.item i] else []
def read (i : Fin n) (w : List (Edge n)) : Wires := w.flatMap (Edge.part i)

def Edge.pick (b : Flag n) (x y : Edge n) : Edge n :=
  ⟨(b.both x.on).either (b.inv.both y.on),b.pick x.a y.a,b.pick x.r y.r,b.pick x.c y.c⟩

def Edge.mask (b : Flag n) (z : Edge n) : Edge n := {z with on := z.on.both b}
def Edge.change (f : Data n → Data n) (z : Edge n) := {z with r := f z.r, c := f z.c}
def changeList (f : Data n → Data n) (w : List (Edge n)) := w.map (Edge.change f)

variable (i : Fin n) (x y : Edge n) (b : Flag n) (w : List (Edge n))

@[simp] theorem read_nil : read i [] = [] := rfl
@[simp] theorem read_cons : read i (x::w) = x.part i ++ read i w := rfl
@[simp] theorem read_append (v : List (Edge n)) : read i (w++v) = read i w ++ read i v := by
  simp [read]

@[simp] theorem Edge.pick_on : (pick b x y).on.atRow i ↔
    (b.atRow i ∧ x.on.atRow i) ∨ (¬ b.atRow i ∧ y.on.atRow i) := by simp [pick]

@[simp] theorem Edge.pick_item : (pick b x y).item i = if b.atRow i then x.item i else y.item i := by
  by_cases h : b.atRow i <;> simp [pick,item,h]

@[simp] theorem Edge.pick_part : (pick b x y).part i = if b.atRow i then x.part i else y.part i := by
  by_cases h : b.atRow i <;> simp [part,h]

@[simp] theorem Edge.mask_part : (mask b x).part i = if b.atRow i then x.part i else [] := by
  by_cases h : b.atRow i <;> simp [part,mask,h,item]

theorem read_change {f : Data n → Data n} {g : Rename} (hf : ∀ a, (f a).atRow i = g (a.atRow i)) :
    read i (changeList f w) = moveLegs g (read i w) := by
  induction w with
  | nil => rfl
  | cons z w ih =>
    change read i (z.change f :: changeList f w) = _
    rw [read_cons,ih,read_cons]
    by_cases h : z.on.atRow i <;> simp [Edge.part,Edge.item,Edge.change,moveLegs,h,hf]

structure Picked (n : ℕ) where
  word : List (Edge n)
  left : Data n
  right : Data n

def Picked.result (i : Fin n) (a : Picked n) :=
  (read i a.word,a.left.atRow i,a.right.atRow i)

/-- A pass moves the pending factor right until its site is reached.
After a strict insertion the pending factor becomes ordinary output. -/
def put : Flag n → Edge n → List (Edge n) → Picked n
  | _, z, [] => ⟨[z],Data.num n 0,Data.num n 0⟩
  | p, z, t::w =>
    let active := p.both z.on
    let hit := (active.both t.on).both (z.a.same t.a)
    let pass := active.both (t.on.inv.either (t.a.ge z.a).inv)
    let u := Edge.pick pass t {z with c := hit.pick t.c z.c}
    let y := put pass (Edge.pick pass z (t.mask hit.inv)) w
    ⟨u::y.word,hit.pick z.c y.left,hit.pick t.r y.right⟩

def scalarPut (i : Fin n) (p : Flag n) (z : Edge n) (w : List (Edge n)) :=
  if p.atRow i ∧ z.on.atRow i then insertUnit (z.item i) (read i w)
  else (z.part i ++ read i w,0,0)

set_option maxHeartbeats 1500000 in
theorem put_eq : (put b x w).result i = scalarPut i b x w := by
  induction w generalizing b x with
  | nil => by_cases hx : x.on.atRow i <;> by_cases hb : b.atRow i <;>
      simp [put,Picked.result,scalarPut,Edge.part,hx,hb,insertUnit]
  | cons t w ih =>
    let active := b.both x.on
    let hit := (active.both t.on).both (x.a.same t.a)
    let pass := active.both (t.on.inv.either (t.a.ge x.a).inv)
    let z := Edge.pick pass x (t.mask hit.inv)
    have h := ih z pass
    have hl : (put pass z w).left.atRow i = (scalarPut i pass z w).2.1 :=
      congrArg (fun a => a.2.1) h
    have hr : (put pass z w).right.atRow i = (scalarPut i pass z w).2.2 :=
      congrArg (fun a => a.2.2) h
    have hw : read i (put pass z w).word = (scalarPut i pass z w).1 := congrArg Prod.fst h
    rw [put,Picked.result,read_cons,Flag.at_pick,Flag.at_pick,hw,hl,hr]
    by_cases hact : b.atRow i ∧ x.on.atRow i
    · obtain ⟨hb,hx⟩ := hact
      by_cases ht : t.on.atRow i
      · rcases lt_trichotomy (x.a.atRow i) (t.a.atRow i) with ha|ha|ha
        · simp [scalarPut,z,pass,hit,active,hb,hx,ht,ha.ne,ha.le,ha,Edge.part,Edge.mask,
            Edge.item,Edge.pick,insertUnit]
        · simp [scalarPut,z,pass,hit,active,hb,hx,ht,ha,Edge.part,Edge.mask,Edge.item,Edge.pick,
            insertUnit]
        · simp [scalarPut,z,pass,hit,active,hb,hx,ht,ha.ne',ha.not_ge,ha.not_gt,Edge.part,
            Edge.mask,Edge.item,Edge.pick,insertUnit]
      · simp [scalarPut,z,pass,hit,active,hb,hx,ht,Edge.part,Edge.mask,Edge.item,Edge.pick]
    · simp [scalarPut,z,pass,hit,active,hact,Edge.part,Edge.mask,Edge.item,Edge.pick]

end Nematic.Batch
