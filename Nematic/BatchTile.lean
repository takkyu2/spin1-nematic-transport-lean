module

public import Nematic.BatchOuter

/-!
# Factored Gram forms split into separately checked panels
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Batch

open Radix
open Diagram

open Finset

structure Tile (d : ℕ) where
  input : Input (2^d)
  factors : List ℕ

variable {d e w p q b r t k : ℕ} {ω : State} {v : ℕ → ℝ}

def Tile.showing (q : ℕ) (a : Tile d) : Frame :=
  ⟨Fin (2^d),inferInstance,a.input.atRow,fun z i => intensity q a.factors z i⟩

def tile (w b p q k r : ℕ) (a : Tile d) (c : Tile e) (z : Ticket (2^(d+e))) : Panel :=
  Panel.wrap (d+e) (applyRows w b p k
    (across d e q w p a.factors c.factors) (gridPair d e r a.input c.input) z)

def tileOK (w b p q k r t : ℕ) (a : Tile d) (c : Tile e) (z : Ticket (2^(d+e))) :=
  decide (Room q p w a.factors ∧ r ≤ 1023 ∧ b+16*(k+1) ≤ w ∧
    a.factors.length = t ∧ c.factors.length = t) &&
  a.input.safe.test && c.input.safe.test &&
  ready b p k (gridPair d e r a.input c.input) z

theorem tile_spec (ht : TI ω) (hs : PointGroup.Symmetric ω) (hv : Reads ω k v)
    {a : Tile d} {c : Tile e} {z : Ticket (2^(d+e))}
    (hz : tileOK w b p q k r t a c z = true) :
    Earns (kernel ω r) v w b t (tile w b p q k r a c z) (a.showing q) (c.showing q) := by
  simp only [tileOK,Bool.and_eq_true,decide_eq_true_eq] at hz
  obtain ⟨⟨⟨⟨hm,hr,hw,hx,hy⟩,ha⟩,hc⟩,hz⟩ := hz
  rw [Earns,tile,Panel.cost_wrap,pair_tally ht hs hv hr ha hc (stores_across d e hm _) hm.1 hw z hz]
  have he (i : Fin (2^d)) (j : Fin (2^e)) : ((i:ℕ)+2^d*(j:ℕ))%2^d = i :=
    (address i.isLt j).1
  have hf (i : Fin (2^d)) (j : Fin (2^e)) : ((i:ℕ)+2^d*(j:ℕ))/2^d = j :=
    (address i.isLt j).2
  simp only [he,hf,dots_eq hx hy,Finset.sum_mul]
  unfold amount
  rw [sum_comm (s:=range t)]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  rfl

end Nematic.Batch
