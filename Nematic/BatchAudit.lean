module

public import Nematic.BatchRack

/-!
# Independent bounds on the signed residue of each bucket
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Batch

open Radix
open Diagram

open Finset Diagram.Square

variable {w b d m n p k e r budget : ℕ} {v : ℕ → ℝ} {ω : State}

structure Audit where
  pos : Panel
  neg : Panel
  order : Sorting

def Audit.ok (w b d m budget : ℕ) (a r : Panel) (u : Audit) :=
  within w b d m budget u.pos u.neg &&
    a.check w b (r.link w (u.pos.link w (u.neg.opposite w b))) u.order

theorem Audit.bound (hl : Local ω) (hv : Reads ω k v) {a r : Panel} {u : Audit}
    (h : u.ok w b d m budget a r = true) :
    a.cost w b v ≤ r.cost w b v + budget := by
  rw [ok,Bool.and_eq_true] at h
  rw [a.checked h.2 v,Panel.link_cost]
  exact add_le_add le_rfl (allow hl hv h.1)

def Limits (v : ℕ → ℝ) (w b budget : ℕ) (a r : Rack) (i : ℕ) :=
  (a i).cost w b v ≤ (r i).cost w b v + budget

theorem summarize {a r c : Rack}
    (h : ∀ i<n, Limits v w b budget (couple w a c) r i)
    (ha : 0 ≤ (spread w n a).cost w b v) (hc : 0 ≤ (spread w n c).cost w b v) :
    0 ≤ (spread w n r).cost w b v + (n*budget:ℕ) := by
  have hh := Finset.sum_le_sum (s:=range n) fun i hi => h i (mem_range.mp hi)
  simp only [sum_add_distrib,← spread_cost,couple_cost,
    sum_const,card_range,nsmul_eq_mul] at hh
  rw [Nat.cast_mul]
  exact (add_nonneg ha hc).trans hh

def Pieces (P : ℕ → Prop) : ℕ → ℕ → Prop
  | 0, _ => True
  | n+1,i => P i ∧ Pieces P n (i+1)

theorem stitch (P : ℕ → Prop) (h : Pieces P n 0) : ∀ i<n, P i := by
  suffices ∀ m j, Pieces P m j → ∀ i, j ≤ i → i < j+m → P i by
    intro i hi
    exact this n 0 h i (by omega) (by omega)
  intro m
  induction m with
  | zero => intros; omega
  | succ m ih =>
    intro j hh i hl hu
    rw [Pieces] at hh
    rcases eq_or_lt_of_le hl with rfl|hl
    · exact hh.1
    exact ih _ hh.2 i hl (by omega)

variable {u : Heights} {a : Sheet u d} {c : Sheet u e} {t : Table8 d e}

def Table8.closed (w b p k r n : ℕ) (a : Sheet u d) (c : Sheet u e)
    (t : Table8 d e) (g : G) (z : Ticket (2^(d+e))) (y : Rack) (s : Sorting) :=
  t.safe w b p k r a c g z &&
    (t.panel w b p k r a c g z).check w b (spread w n y) s

theorem Table8.close (ht : TI ω) (hs : PointGroup.Symmetric ω)
    (hv : Reads ω k v) (h : t.Correct a c)
    {g : G} {z : Ticket (2^(d+e))} {y : Rack} {s : Sorting}
    (hz : t.closed w b p k r n a c g z y s = true) :
    (spread w n y).cost w b v = Square.cost ω r a.view c.view g := by
  rw [closed,Bool.and_eq_true] at hz
  rw [← (t.panel w b p k r a c g z).checked hz.2 v]
  exact Table8.price_eq ht hs hv h hz.1

end Nematic.Batch
