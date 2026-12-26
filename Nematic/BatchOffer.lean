module

public import Nematic.BatchTurn

/-!
# Separate checks for the eight relative orientations
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Batch

open Radix
open Diagram
open Crate Crate.Shape Diagram.Square Finset


variable {u : Heights} {ω : State} {v : ℕ → ℝ} {p w b k r d e : ℕ}
  {a : Sheet u d} {c : Sheet u e} {t : Table8 d e}

def Table8.panel (w b p k r : ℕ) (a : Sheet u d) (c : Sheet u e)
    (t : Table8 d e) (g : G) (z : Ticket (2^(d+e))) :=
  Panel.wrap (d+e) <| applyRows w b p k ((t.face g).blend w p g)
    (gridPair d e r (rotateInput Square.unit a.a) (rotateInput g c.a)) z

def Table8.safe (w b p k r : ℕ) (a : Sheet u d) (c : Sheet u e)
    (t : Table8 d e) (g : G) (z : Ticket (2^(d+e))) :=
  decide (0 < p ∧ p ≤ w ∧ r ≤ 1023 ∧ b+16*(k+1) ≤ w) &&
  (t.face g).narrow p && (rotateInput Square.unit a.a).safe.test &&
  (rotateInput g c.a).safe.test &&
  ready b p k (gridPair d e r (rotateInput Square.unit a.a) (rotateInput g c.a)) z

theorem Table8.price_eq (ht : TI ω) (hs : PointGroup.Symmetric ω)
    (hv : Reads ω k v) (h : t.Correct a c)
    {g : G} {z : Ticket (2^(d+e))}
    (hz : t.safe w b p k r a c g z = true) :
    (t.panel w b p k r a c g z).cost w b v = Square.cost ω r a.view c.view g := by
  simp only [safe,Bool.and_eq_true,decide_eq_true_eq] at hz
  obtain ⟨⟨⟨⟨⟨hp,hpw,hr,hw⟩,hm⟩,ha⟩,hc⟩,hz⟩ := hz
  have hh := Six.stores hm hp hpw g
  change Stores w p (2^d * 2^e) _ _ at hh
  rw [← pow_add] at hh
  rw [panel,Panel.cost_wrap,pair_tally ht hs hv hr ha hc hh hp hw z hz]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  rw [get h,rotated,rotated]
  rfl

def combine8 (w : ℕ) (f : G → Panel) :=
  let pair := fun i j => (f (i,j,true)).link w (f (i,j,false))
  let half := fun i => (pair i true).link w (pair i false)
  (half true).link w (half false)

theorem offer (ht : TI ω) (hs : PointGroup.Symmetric ω)
    {f : G → Panel}
    (h : ∀ g, (f g).cost w b v = Square.cost ω r a.view c.view g) :
    Earns (kernel8 ω r) v w b (height u) (combine8 w f) a.view.frame c.view.frame := by
  rw [Earns,charge ht hs]
  simp only [combine8,Panel.link_cost,h,Fintype.sum_prod_type,Fintype.sum_bool]

theorem eight {F : G → Prop}
    (h0 : F (false,false,false)) (h1 : F (false,false,true))
    (h2 : F (false,true,false)) (h3 : F (false,true,true))
    (h4 : F (true,false,false)) (h5 : F (true,false,true))
    (h6 : F (true,true,false)) (h7 : F (true,true,true)) : ∀ g, F g := by
  rintro ⟨(_|_),(_|_),(_|_)⟩ <;> assumption

end Nematic.Batch
