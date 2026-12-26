module

public import Nematic.BatchGrid

/-!
# Shared and independent colour sums on two lists of probes
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Batch

open Radix
open Diagram

variable {n : ℕ}

def Input.safe (u : Input n) :=
  ((Data.num n 1023).ge u.size).both
    (every (fun z => ((Data.num n 8191).ge z.r).both ((Data.num n 8191).ge z.c)) u.word)

def leftOpen (k : ℕ) (x y z : Data n) :=
  let a := (Data.num n k).plus x
  (z.ge a).pick (a.plus y) z

def rightOpen (k : ℕ) (x z : Data n) :=
  (z.ge (Data.num n k)).pick (z.plus x) z

def pair (k : ℕ) (a b : Input n) : Input n :=
  ⟨((Data.num n k).plus a.size).plus b.size,
    changeList (leftOpen k a.size b.size) (reverse a.word) ++
    changeList (rightOpen k a.size) b.word⟩

variable (i : Fin n) (k : ℕ) (a b : Input n)

theorem leftOpen_eq (hk : k ≤ 1023) (ha : a.safe.atRow i) (hb : b.safe.atRow i)
    (z : Data n) :
    (leftOpen k a.size b.size z).atRow i =
      if z.atRow i < k+a.size.atRow i then z.atRow i else k+a.size.atRow i+b.size.atRow i := by
  simp [Input.safe] at ha hb
  simp [leftOpen,Nat.mod_eq_of_lt (show k<32768 by omega),
    Nat.mod_eq_of_lt (show k+a.size.atRow i < 32768 by omega),
    Nat.mod_eq_of_lt (show k+a.size.atRow i+b.size.atRow i < 32768 by omega)]
  split_ifs <;> omega

theorem rightOpen_eq (hk : k ≤ 1023) (ha : a.safe.atRow i) (hb : b.safe.atRow i) :
    read i (changeList (rightOpen k a.size) b.word) =
      moveLegs (fun z => if z < k then z else z + a.size.atRow i) (read i b.word) := by
  have hh (z : Data n) : (rightOpen k a.size z).atRow i =
      (if z.atRow i < k then z.atRow i else (z.atRow i + a.size.atRow i)%32768) := by
    simp [rightOpen,Nat.mod_eq_of_lt (show k<32768 by omega)]
    split_ifs <;> omega
  rw [read_change i _ (g:=fun z => if z < k then z else (z + a.size.atRow i)%32768) hh]
  simp [Input.safe] at ha hb
  unfold moveLegs
  apply List.map_congr_left
  intro z hz
  obtain ⟨t,ht,hz⟩ := List.mem_flatMap.mp hz
  have hv := hb.2 t ht
  simp [Edge.part] at hz
  rw [hz.2]
  simp [Edge.item,Nat.mod_eq_of_lt (show t.r.atRow i+a.size.atRow i<32768 by omega),
    Nat.mod_eq_of_lt (show t.c.atRow i+a.size.atRow i<32768 by omega)]
  exact ⟨rfl,rfl⟩

theorem pair_eq (hk : k ≤ 1023) (ha : a.safe.atRow i) (hb : b.safe.atRow i) :
    (pair k a b).atRow i = product k (a.atRow i) (b.atRow i) := by
  have hl := leftOpen_eq i k a b hk ha hb
  have hr := rightOpen_eq i k a b hk ha hb
  simp [Input.safe] at ha hb
  simp only [Input.atRow,pair,product,read_append,hr,Data.at_plus,Data.at_num]
  rw [read_change i _
    (g:=fun z => if z < k+a.size.atRow i then z else k+a.size.atRow i+b.size.atRow i) hl,
    read_reverse,Nat.mod_eq_of_lt (show k<32768 by omega),
    Nat.mod_eq_of_lt (show k+a.size.atRow i < 32768 by omega),
    Nat.mod_eq_of_lt (show k+a.size.atRow i+b.size.atRow i < 32768 by omega)]
  rfl

theorem Index.safe {m : ℕ} (h : Index n m) (j : Fin m) :
    (h.input a).safe.atRow j ↔ a.safe.atRow (h.source j) := by
  simp [Input.safe,input,edge]

def gridPair (d e k : ℕ) (a : Input (2^d)) (b : Input (2^e)) :=
  pair k ((gridLeft d e).input a) ((gridRight d e).input b)

theorem gridPair_eq {d e : ℕ} {a : Input (2^d)} {b : Input (2^e)}
    (hk : k ≤ 1023) (ha : a.safe.test = true) (hb : b.safe.test = true)
    (j : Fin (2^(d+e))) :
    (gridPair d e k a b).atRow j =
      product k (a.atRow (xi d e j)) (b.atRow (yi d e j)) := by
  rw [gridPair,pair_eq j _ _ _ hk,Index.at_input,Index.at_input]
  · rfl
  · rw [Index.safe]; exact a.safe.of_test _ ha
  · rw [Index.safe]; exact b.safe.of_test _ hb

end Nematic.Batch
