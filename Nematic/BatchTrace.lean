module

public import Nematic.BatchFuse

/-!
# Parallel elimination of unused colours and diagonal traces
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Batch

open Radix
open Diagram

variable {n : ℕ} {ω : State}

def switchAt (s a b y : Data n) : Data n :=
  ((a.ge s).either (b.ge s)).pick y ((y.same a).pick b ((y.same b).pick a y))

def perm (s : Data n) : List (Data n × Data n) → List (Edge n) → List (Edge n)
  | [], w => w
  | (a,b)::p, w => perm s p (changeList (switchAt s a b) w)

variable (i : Fin n) (s a b : Data n) (w : List (Edge n))

theorem switchAt_eq :
    value ω (s.atRow i) (read i (changeList (switchAt s a b) w)) =
      value ω (s.atRow i) (read i w) := by
  by_cases h : s.atRow i ≤ a.atRow i ∨ s.atRow i ≤ b.atRow i
  · have hh (x) : (switchAt s a b x).atRow i = id (x.atRow i) := by simp [switchAt,h]
    rw [read_change i w hh]
    simp [moveLegs]
  · have hh (x) : (switchAt s a b x).atRow i =
        Diagram.transpose (a.atRow i) (b.atRow i) (x.atRow i) := by
      simp [switchAt,h,Diagram.transpose]
    rw [read_change i w hh]
    simp only [not_or,not_le] at h
    simpa [rewire,h] using
      rewire_spec (ω:=ω) (s.atRow i) [(a.atRow i,b.atRow i)] (read i w)

theorem perm_eq (p : List (Data n × Data n)) :
    value ω (s.atRow i) (read i (perm s p w)) = value ω (s.atRow i) (read i w) := by
  induction p generalizing w with
  | nil => rfl
  | cons q p ih => rw [perm,ih,switchAt_eq]

structure Erased (n : ℕ) where
  word : List (Edge n)
  ok : Flag n
  free : Flag n

/-- Remove one label. The input switch lets shorter rows skip this step. -/
def remove (p : Flag n) (k : Data n) : List (Edge n) → Erased n
  | [] => ⟨[],Flag.yes n,Flag.yes n⟩
  | z::v =>
    let h := remove p k v
    let t := p.both z.on
    let a := z.r.same k
    let b := z.c.same k
    let clear := (t.both (a.either b)).inv
    let allowed := clear.either (h.free.both (a.both b))
    ⟨z.mask clear :: h.word,h.ok.both allowed,h.free.both clear⟩

variable (p : Flag n)

theorem remove_free (h : (remove p s w).free.atRow i) :
    read i (remove p s w).word = read i w ∧ (p.atRow i → absent (s.atRow i) (read i w) = true) := by
  induction w with
  | nil => simp [remove,absent]
  | cons z v ih =>
    rw [remove] at h ⊢
    obtain ⟨hh,ht⟩ := (Flag.at_both ..).mp h
    obtain ⟨ha,hb⟩ := ih hh
    rw [read_cons,Edge.mask_part,ite_eq_left ht,ha,read_cons]
    refine ⟨rfl,fun hp => ?_⟩
    by_cases hz : z.on.atRow i
    · simp [hp,hz] at ht
      simpa [Edge.part,Edge.item,hz,absent,ht] using hb hp
    · simpa [Edge.part,hz] using hb hp

theorem remove_off (h : ¬p.atRow i) :
    read i (remove p s w).word = read i w ∧ (remove p s w).free.atRow i := by
  induction w with
  | nil => simp [remove]
  | cons z v ih => simp [remove,h,ih]

theorem remove_eq (hp : p.atRow i) (h : (remove p s w).ok.atRow i) :
    peel (s.atRow i) (read i w) =
      some (if (remove p s w).free.atRow i then 3 else 1, read i (remove p s w).word) := by
  induction w with
  | nil => simp [peel,remove]
  | cons z w ih =>
    rw [remove] at h ⊢
    obtain ⟨hv,ht⟩ := (Flag.at_both ..).mp h
    have he := ih hv
    by_cases hz : z.on.atRow i
    · by_cases ha : z.r.atRow i = s.atRow i
      · simp [hp,hz,ha] at ht
        obtain ⟨hh,hb⟩ := ht
        obtain ⟨hr,hm⟩ := remove_free i s w p hh
        simp [Edge.part,hz,Edge.item,peel,ha,hb,hm hp,hp,hr,Edge.mask]
      · have hb : z.c.atRow i ≠ s.atRow i := by simpa [hp,hz,ha] using ht
        simp [Edge.part,hz,Edge.item,peel,ha,hb,he,Edge.mask]
    · simpa [Edge.part,Edge.mask,hz] using he

end Nematic.Batch
