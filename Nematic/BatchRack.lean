module

public import Nematic.BatchOffer
public import Nematic.BatchFee

/-!
# Distributing a ledger over independent finite buckets
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Batch

open Radix
open Diagram

open Finset Diagram.Square

abbrev Rack := ℕ → Panel

def spread (w n : ℕ) (a : Rack) := Panel.sum w ((List.range n).map a)
def couple (w : ℕ) (a c : Rack) : Rack := fun i => (a i).link w (c i)
def unitRack (p : Panel) : Rack := fun i => if i=0 then p else ⟨0,0⟩

variable {w b n t : ℕ} {v : ℕ → ℝ}

theorem spread_cost (a : Rack) : (spread w n a).cost w b v =
    ∑ i ∈ range n, (a i).cost w b v := by
  rw [spread,Panel.sum_cost,List.map_map]
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ,List.map_append,List.sum_append,ih,sum_range_succ]; simp

theorem couple_cost (a c : Rack) : (spread w n (couple w a c)).cost w b v =
    (spread w n a).cost w b v + (spread w n c).cost w b v := by
  simp only [spread_cost,couple,Panel.link_cost,sum_add_distrib]

theorem unit_cost (hn : 0 < n) (p : Panel) :
    (spread w n (unitRack p)).cost w b v = p.cost w b v := by
  rw [spread_cost,sum_eq_single_of_mem 0 (mem_range.mpr hn)]
  · simp [unitRack]
  · intro i _ hi; simp [unitRack,hi,Panel.cost]

def Credit (M : Form) (v : ℕ → ℝ) (w b t n : ℕ) (p : Rack) (a c : Batch.Frame) :=
  Earns M v w b t (spread w n p) a c

variable {M : Form} {a c e : Batch.Frame} {x y p : Rack}

theorem Credit.join (hx : Credit M v w b t n x a c) (hy : Credit M v w b t n y a e) :
    Credit M v w b t n (couple w x y) a (c.join e) := by
  unfold Credit Earns at *
  rw [couple_cost,hx,hy,amount_leg]

theorem Credit.symm (hx : Credit M v w b t n x a c) (hm : Positive M) :
    Credit M v w b t n x c a := Earns.symm hx hm

def corner (w : ℕ) (x y p : Rack) := couple w (couple w x (couple w y y)) p

theorem Credit.square (hx : Credit M v w b t n x a a) (hy : Credit M v w b t n y a c)
    (hp : Credit M v w b t n p c c) (hm : Positive M) :
    Credit M v w b t n (corner w x y p) (a.join c) (a.join c) := by
  unfold Credit Earns at *
  rw [corner,couple_cost,couple_cost,couple_cost,hx,hy,hp,amount_square hm]

theorem Credit.nonneg (hx : Credit M v w b t n x a a) (hm : Positive M) :
    0 ≤ (spread w n x).cost w b v := Earns.nonneg hx hm

def bundle (w : ℕ) (f : G → Rack) : Rack := fun i => combine8 w (fun g => f g i)

theorem credit_of_offer {u : Heights} {ω : State} {r d e : ℕ}
    {a : Sheet u d} {c : Sheet u e}
    (ht : TI ω) (hs : PointGroup.Symmetric ω) {f : G → Rack}
    (h : ∀ g, (spread w n (f g)).cost w b v = Square.cost ω r a.view c.view g) :
    Credit (kernel8 ω r) v w b (height u) n (bundle w f) a.view.frame c.view.frame := by
  have he := offer (f:=fun g => spread w n (f g)) ht hs h
  unfold Credit Earns
  rw [← he]
  simp only [bundle,combine8,Panel.link_cost,spread_cost,sum_add_distrib]

end Nematic.Batch
