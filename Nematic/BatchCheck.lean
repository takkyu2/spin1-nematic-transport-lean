module

public import Nematic.BatchMotion
public import Nematic.WireGram

/-!
# Evaluation identity for simultaneous diagram receipts
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Batch

open Radix
open Diagram

variable {n : ℕ} {ω : State}

def every {α : Type} (p : α → Flag n) : List α → Flag n
  | [] => Flag.yes n
  | z::w => (p z).both (every p w)

def Action.safe (g : Action n) (w : List (Edge n)) :=
  every (fun z => z.on.inv.either (g.good z.a)) w

def Action.cross (g : Action n) (w : List (Edge n)) :=
  w.map fun z => {z with a := g.xy z.a}

variable (i : Fin n) (g : Action n) (w : List (Edge n))

@[simp] theorem at_every {α : Type} (p : α → Flag n) (xs : List α) :
    (every p xs).atRow i ↔ ∀ x ∈ xs, (p x).atRow i := by
  induction xs <;> simp_all [every]

@[simp] theorem site_encode (a : ℕ) : Diagram.encode (site a) = a := by
  simp [Diagram.encode,site]
  omega

theorem cross_eq (h : (g.safe w).atRow i) :
    (g.get i).safe (read i w) = true ∧
    read i (g.cross w) = (g.get i).rename (read i w) := by
  induction w with
  | nil => exact ⟨rfl,rfl⟩
  | cons z w ih =>
    obtain ⟨hx,hy⟩ := (Flag.at_both ..).mp h
    obtain ⟨ha,hb⟩ := ih hy
    rw [Action.cross,List.map_cons,read_cons,← Action.cross,read_cons,hb]
    by_cases hz : z.on.atRow i
    · have hg : (g.good z.a).atRow i := by simpa [hz] using hx
      have hr := xy_spec i g z.a hg
      simpa [Edge.part,hz,Edge.item,Motion.safe,Motion.rename,← hr] using ha
    · simpa [Edge.part,hz] using ha

def act (g : Action n) (w : List (Edge n)) := orient g.adj (g.cross w)

theorem act_eq (ht : TI ω) (hs : PointGroup.Symmetric ω) (h : (g.safe w).atRow i) (k : ℕ) :
    value ω k (read i (act g w)) = value ω k (read i w) := by
  obtain ⟨ha,hb⟩ := cross_eq i g w h
  rw [act,read_orient,hb]
  split
  · rw [dagger_spec ht.1,motion_spec ht hs _ _ _ ha]
  · rw [motion_spec ht hs _ _ _ ha]

structure Input (n : ℕ) where
  size : Data n
  word : List (Edge n)

def Input.atRow (a : Input n) (i : Fin n) : Drawing := ⟨a.size.atRow i,read i a.word⟩

structure Ticket (n : ℕ) where
  g : Action n
  p : Plan n

def process (v : Input n) (x : Ticket n) : Result n :=
  let u := clear v.size (act x.g v.word) x.p
  {u with ok := (x.g.safe v.word).both u.ok}

theorem process_eq (ht : TI ω) (hs : PointGroup.Symmetric ω) (v : Input n) (x : Ticket n)
    (ok : (process v x).ok.atRow i) :
    expect ω (v.atRow i) =
      factors i (process v x).loops * value ω (x.p.keep.atRow i) (read i (process v x).word) := by
  obtain ⟨ha,hb⟩ := (Flag.at_both ..).mp ok
  change value ω (v.size.atRow i) (read i v.word) = _
  rw [← act_eq i x.g _ ht hs ha]
  exact clear_eq i _ _ ht.1 _ hb

end Nematic.Batch
