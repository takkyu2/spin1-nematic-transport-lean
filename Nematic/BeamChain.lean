module

public import Nematic.WireList
public import Nematic.BatchPost

/-!
# Parallel evaluation of products of exchange and contraction matrices
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Beam

open Radix Diagram Batch Finset


/-- The Boolean field chooses the contraction. Every lane has its own choice. -/
structure Bar (n : ℕ) where
  sing : Flag n
  x : Data n
  y : Data n

variable {n : ℕ} (i : Fin n)

def Bar.link (a : Bar n) : Stencil.Link ℕ :=
  (decide (a.sing.atRow i),a.x.atRow i,a.y.atRow i)

def Bar.units (j : ℕ) (a : Bar n) : List (Edge n) :=
  let r := Data.num n j
  let c := Data.num n (j+1)
  [⟨Flag.yes n,a.x,r,c⟩,⟨Flag.yes n,a.y,a.sing.pick r c,a.sing.pick c r⟩]

def lay (j : ℕ) (w : List (Bar n)) : List (Edge n) :=
  match w with
  | [] => []
  | z::u => z.units j ++ lay (j+2) u

def strip (w : List (Bar n)) : Input n :=
  ⟨Data.num n (2*w.length),lay 0 w⟩

theorem size_eq (w : Stencil.Chain ℕ) : (drawChain w).n = 2*w.length := by
  induction w with
  | nil => rfl
  | cons e w ih =>
    rcases e with ⟨b,x,y⟩
    simp only [drawChain,Diagram.next,ih,List.length_cons]
    omega

theorem lay_eq (j : ℕ) (w : List (Bar n)) (h : j+2*w.length < 32768) :
    read i (lay j w) =
      moveLegs (j+·) (drawChain (w.map (Bar.link i))).arrows := by
  induction w generalizing j with
  | nil => rfl
  | cons z u ih =>
    simp only [List.length_cons] at h
    have hj : j+1 < 32768 := by omega
    have hz : j < 32768 := by omega
    rw [lay,read_append,ih _ (by omega),List.map_cons]
    by_cases ha : z.sing.atRow i <;>
      simp [Bar.units,Bar.link,Edge.part,Edge.item,ha,Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hz,
        drawChain,Diagram.next,moveLegs,Function.comp_def,add_assoc]

theorem strip_eq (w : List (Bar n)) (h : 2*w.length < 32768) :
    (strip w).atRow i = drawChain (w.map (Bar.link i)) := by
  have he := lay_eq i 0 w (by omega)
  have extD (a b : Drawing) (hn : a.n=b.n) (hw : a.arrows=b.arrows) : a=b := by
    cases a; cases b; congr
  apply extD
  · simp [Input.atRow,strip,size_eq,Nat.mod_eq_of_lt h]
  · simpa [Input.atRow,strip,moveLegs] using he

def pos (x : Data n) := site (x.atRow i)
def cells (xs : List (Data n)) := (xs.map (pos i)).toFinset
def apart (x : Data n) (xs : List (Data n)) :=
  every (fun y => (x.same y).inv) xs

def distinct : List (Data n) → Flag n
  | [] => Flag.yes n
  | x::xs => (apart x xs).both (distinct xs)

@[simp] theorem apart_iff (x : Data n) (xs : List (Data n)) :
    (apart x xs).atRow i ↔ pos i x ∉ cells i xs := by
  simp [apart,cells,pos,site_inj.eq_iff,eq_comm]

theorem nodup (xs : List (Data n)) (h : (distinct xs).atRow i) :
    (xs.map (pos i)).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [distinct,Flag.at_both,apart_iff] at h
    rw [List.map_cons,List.nodup_cons]
    exact ⟨by simpa [cells] using h.1,ih h.2⟩

structure Sample (n : ℕ) where
  homes : List (Data n)
  word : List (Bar n)

def Sample.ok (u : Sample n) :=
  (distinct u.homes).both (every (fun a => ((apart a.x u.homes).inv).both
    (apart a.y u.homes).inv) u.word)

def Sample.onGrid (u : Sample n) :=
  Stencil.rename site (u.word.map (Bar.link i))

theorem support (u : Sample n) (h : u.ok.atRow i) :
    Stencil.within (u.onGrid i) (· ∈ cells i u.homes) := by
  simp only [Sample.ok,Flag.at_both,at_every,Flag.at_inv,apart_iff,not_not] at h
  intro e he
  simp only [Sample.onGrid,Stencil.rename,List.mem_map] at he
  obtain ⟨_,⟨a,ha,rfl⟩,rfl⟩ := he
  exact h.2 a ha

end Nematic.Beam
