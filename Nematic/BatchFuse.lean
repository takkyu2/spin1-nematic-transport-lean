module

public import Nematic.BatchInsert

/-!
# Simultaneous fusions with checked colour identifications
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Batch

open Radix
open Diagram

variable {n : ℕ}

structure Merge (n : ℕ) where
  size : Data n
  high : Data n
  low : Data n
  act : Flag n

def merge (s a b : Data n) : Merge n :=
  let k := a.ge b
  let u := k.pick a b
  let v := k.pick b a
  ⟨s,u,v,(a.same b).inv⟩

def Merge.valid (m : Merge n) := m.act.inv.either (m.high.ge m.size).inv
def Merge.count (m : Merge n) := m.act.pick m.size.dec m.size
def Merge.apply (m : Merge n) (x : Data n) :=
  m.act.pick ((x.same m.high).pick m.low ((x.same m.size.dec).pick m.high x)) x

variable (i : Fin n) (s a b x : Data n)

@[simp] theorem merge_valid :
    (merge s a b).valid.atRow i ↔
      a.atRow i = b.atRow i ∨ max (a.atRow i) (b.atRow i) < s.atRow i := by
  rcases le_total (a.atRow i) (b.atRow i) with h|h
  · rw [max_eq_right h]
    rcases h.eq_or_lt with h|h
    · simp [Merge.valid,merge,h]
    · simp [Merge.valid,merge,h.not_ge]
  · simp [Merge.valid,merge,h]

@[simp] theorem merge_count :
    (merge s a b).count.atRow i =
      if a.atRow i = b.atRow i then s.atRow i else s.atRow i - 1 := by
  by_cases h : a.atRow i = b.atRow i <;> simp [Merge.count,merge,h]

def nextMap (s a b : ℕ) : Rename :=
  if a = b then id else Diagram.join (s-1) (max a b) (min a b)

@[simp] theorem merge_apply :
    ((merge s a b).apply x).atRow i = nextMap (s.atRow i) (a.atRow i) (b.atRow i) (x.atRow i) := by
  rcases lt_trichotomy (a.atRow i) (b.atRow i) with h|h|h
  · simp [Merge.apply,merge,h.ne,h.not_ge,max_eq_right h.le,min_eq_left h.le,nextMap,Diagram.join]
  · simp [Merge.apply,merge,h,nextMap]
  · simp [Merge.apply,merge,h.ne',h.le,nextMap,Diagram.join]

structure Table (n : ℕ) where
  size : Data n
  f : Data n → Data n
  word : List (Edge n)
  ok : Flag n

def Fits (i : Fin n) (a : Table n) (u : Network) :=
  a.size.atRow i = u.count ∧ read i a.word = u.word ∧
    ∀ x, (a.f x).atRow i = u.rename (x.atRow i)

def addEdge (a : Table n) (z : Edge n) :=
  let y := put (Flag.yes n) (z.change a.f) a.word
  let m := merge a.size y.left y.right
  (⟨m.count,m.apply ∘ a.f,changeList m.apply y.word,a.ok.both m.valid⟩ : Table n)

theorem fits_aux {u : Network} {p q : Data n} {v : List (Edge n)} {g : Data n → Data n}
    {t : Data n} (ht : t.atRow i = u.count)
    (hg : ∀ x, (g x).atRow i = u.rename (x.atRow i)) (z : Wire)
    (he : (read i v,p.atRow i,q.atRow i) =
      insertUnit (z.1,u.rename z.2.1,u.rename z.2.2) u.word)
    (ho : (merge t p q).valid.atRow i) (y : Flag n) :
    Fits i ⟨(merge t p q).count,(merge t p q).apply ∘ g,changeList (merge t p q).apply v,y⟩ (fuse u z) := by
  rw [merge_valid,ht] at ho
  have hh := read_change i v (fun x => merge_apply i t p q x)
  dsimp only [Fits,fuse]
  rw [← he,hh,merge_count,ht]
  rcases ho with h|h
  · simp [h,nextMap,moveLegs,hg]
  · by_cases hp : p.atRow i = q.atRow i
    · simp [hp,nextMap,moveLegs,hg]
    · simp [hp,h,nextMap,hg,ht]

theorem fits_step {u : Network} {a : Table n} (ha : Fits i a u) (z : Edge n)
    (ho : (addEdge a z).ok.atRow i) :
    Fits i (addEdge a z) (if z.on.atRow i then fuse u (z.item i) else u) := by
  obtain ⟨ht,hw,hg⟩ := ha
  generalize hy : put (Flag.yes n) (z.change a.f) a.word = y
  unfold addEdge at ho ⊢
  rw [hy] at ho ⊢
  have he := put_eq i (z.change a.f) (Flag.yes n) a.word
  rw [hy,Picked.result,scalarPut,hw] at he
  rw [Flag.at_both] at ho
  split
  next hz =>
    apply fits_aux i ht hg _ _ ho.2
    simpa [Edge.change,Edge.item,hz,hg] using he
  next hz =>
    simp [Edge.change,Edge.part,hz] at he
    rcases he with ⟨hy₁,hy₂,hy₃⟩
    have hh := read_change i y.word (fun x => merge_apply i a.size y.left y.right x)
    simp [Fits,hh,hy₁,hy₂,hy₃,hg,ht,nextMap,moveLegs]

def reduce (s : Data n) : List (Edge n) → Table n
  | [] => ⟨s,id,[],Flag.yes n⟩
  | z::w => addEdge (reduce s w) z

theorem reduce_eq (w : List (Edge n)) (h : (reduce s w).ok.atRow i) :
    Fits i (reduce s w) (simplify (s.atRow i) (read i w)) := by
  induction w with
  | nil => exact ⟨rfl,rfl,fun _ => rfl⟩
  | cons z w ih =>
    rw [reduce] at h ⊢
    have hf := fits_step i (ih ((Flag.at_both i _ _).mp h).1) z h
    by_cases hz : z.on.atRow i <;> simpa [Edge.part,hz,simplify] using hf

end Nematic.Batch
