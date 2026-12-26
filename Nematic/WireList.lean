module

public import Nematic.WireForce

/-!
# Finite integer accounts for all edges meeting a stencil
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Diagram


open Stencil Batch Finset

structure Joint where
  x : ℕ
  y : ℕ
  dir : Bool
  l : Check
  r : Check

def Joint.link (a : Joint) : Patch.Link := (site a.x,a.dir)

def Joint.ok (a : Joint) (k : ℕ) (b : Bool) (w : Chain ℕ) :=
  decide (site a.y = Patch.tip a.link) &&
    a.l.ok k ((b,a.x,a.y)::w) && a.r.ok k (w++[(b,a.x,a.y)])

def Joint.pay (a : Joint) (z : ℤ) : Account := [a.l.entry z,a.r.entry (-z)]

def total (a : List Joint) (z : ℤ) := a.flatMap fun i => i.pay z

def complete (a : List Joint) (k : ℕ) (b : Bool) (w : Chain ℕ) (F : Finset Cell) :=
  decide ((a.map Joint.link).Nodup ∧ (a.map Joint.link).toFinset = Patch.links F) &&
    a.all fun i => i.ok k b w

variable {ω : State} {v : ℕ → ℝ} {k : ℕ} {w : Chain ℕ} {b : Bool} {F : Finset Cell}

theorem joint_pay (ht : TI ω) (hs : PointGroup.Symmetric ω) (hv : Reads ω k v)
    {a : Joint} (h : a.ok k b w = true) (z : ℤ) :
    cash v (a.pay z) =
    z * force ω (rename site w) b a.link.1 (Patch.tip a.link) := by
  simp only [Joint.ok,Bool.and_eq_true,decide_eq_true_eq] at h
  rw [Joint.pay,cash,List.map_cons,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_cons,List.sum_nil,add_zero,a.l.eq ht hs hv h.1.2,a.r.eq ht hs hv h.2]
  simp [rename,onSite,force,Joint.link] at h ⊢
  rw [h.1.1]; ring

theorem total_pay (ht : TI ω) (hs : PointGroup.Symmetric ω) (hv : Reads ω k v)
    {a : List Joint} (h : complete a k b w F = true) (z : ℤ) :
    cash v (total a z) = z * totalForce ω F (rename site w) b := by
  simp only [complete,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  rw [totalForce,← h.1.2]
  have hn := h.1.1
  have hh := h.2
  clear h
  induction a with
  | nil => simp [total]
  | cons i a ih =>
    rw [List.map_cons,List.nodup_cons] at hn
    rw [total,List.flatMap_cons,← total,cash_append,
      joint_pay ht hs hv (hh _ List.mem_cons_self),
      ih hn.2 (fun j hj => hh j (List.mem_cons_of_mem _ hj)),List.map_cons,
      List.toFinset_cons,sum_insert (by simpa using hn.1),mul_add]

structure Balance where
  F : Finset Cell
  word : Chain ℕ
  t : List Joint
  p : List Joint

def Balance.ok (B : Balance) (k : ℕ) :=
  decide (∀ e ∈ rename site B.word, e.2.1 ∈ B.F ∧ e.2.2 ∈ B.F) &&
  complete B.t k false B.word B.F && complete B.p k true B.word B.F

def Balance.drift (B : Balance) (ω : State) :=
  totalForce ω B.F (rename site B.word) false - totalForce ω B.F (rename site B.word) true

def Balance.charge (B : Balance) (s q : ℤ) := total B.t (q-s) ++ total B.p (-(q+s))

theorem Balance.price (B : Balance) {J : ℝ}
    (h : Minimizes J 1 ω) (ht : 0 ≤ 1+2*J) (hu : 0 ≤ -J)
    (hs : PointGroup.Symmetric ω) (hv : Reads ω k v) (hc : B.ok k = true) (s q : ℤ) :
    cash v (B.charge s q) = ((q:ℝ)-s*(1+2*J)) * B.drift ω := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at hc
  rw [charge,cash_append,total_pay h.1 hs hv hc.1.2,total_pay h.1 hs hv hc.2,drift]
  push_cast
  have he := force_eq h ht hu (F:=B.F) (w:=rename site B.word) hc.1.1
  linear_combination 2*(s:ℝ) * he

end Nematic.Diagram
