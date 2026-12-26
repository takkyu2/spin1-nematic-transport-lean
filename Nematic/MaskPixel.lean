module

public import Nematic.MaskNorth

/-!
# Exact prices for ordinary and reflected short filters
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Mask

open Finset Spectral
open RP


open Batch
open Diagram (site)
open Enclosure (upper lower)

variable {ω : State} {v : ℕ → ℝ} {k w b : ℕ} {x : Cell}

theorem d_sites (ht : TI ω) (hs : PointGroup.Symmetric ω) (hx : upper x < 15) :
    dCorr ω (site (start x)) (site (finish x)) = dCorr ω 0 x := by
  have he (f : Cell → Cell) (h : PointGroup.reflect f ω = ω) (a b : Cell) :
      dCorr ω (f a) (f b) = dCorr ω a b := by
    exact (show _ = dCorr (PointGroup.reflect f ω) a b from rfl).trans (by rw [h])
  have hz (a : Cell) : PointGroup.reflect (a + ·) ω = ω := funext (ht.2 a)
  obtain ⟨t,a,b,hm⟩ := reduce_coord x
  have hu := he _ (hs.act t a b) 0 x
  have hf : PointGroup.move t a b 0 = 0 := by
    cases t <;> cases a <;> cases b <;> simp [PointGroup.move,Prod.swap]
  rw [hf,hm] at hu
  rw [step_sites hx]
  exact (by simpa using he _ (hz (site (start x))) 0 (Enclosure.index x) :
    dCorr ω (site (start x)) (site (start x) + Enclosure.index x) = dCorr ω 0 (Enclosure.index x)).trans hu

theorem d_zero (h : Local ω) : dCorr ω 0 0 = -1/3 := by
  have he (a b c d : C) :
      ω [(0,a,b),(0,c,d)] = if b=c then ω [(0,a,d)] else 0 :=
    Diagram.close h [] [] 0 a b c d
  have ht := trace_id h 0
  unfold dCorr repaintMean transMean
  simp [he,Fin.sum_univ_three,C] at ht ⊢
  linarith

def dipole (x : Cell) (z : ℤ) : Account :=
  if x=0 then [(0,-6*z)]
  else [(bondKey true x,-3*z),(bondKey false x,3*z)]

theorem dipole_eq (ht : TI ω) (hs : PointGroup.Symmetric ω)
    (hv : Reads ω k v) (hk : 2 ≤ k) (hx : upper x < 15) (z : ℤ) :
    cash v (dipole x z) = 18 * (z:ℝ) * dCorr ω 0 x := by
  unfold dipole
  split
  next h => rw [h,d_zero ht.1]; simp [read_empty hv ht.1]; ring
  rw [← d_sites ht hs hx]
  simp [read_key hv hx hk,dCorr]
  ring

def pay (m t : Bool) (x : Cell) (z : ℤ) :=
  if t then quadrupole x z else dipole x (if m then z else -z)

def payout (m t : Bool) (p : Wave) := p.flatMap fun z => pay m t z.1 z.2

theorem pay_eq (ht : TI ω) (hs : PointGroup.Symmetric ω)
    (hv : Reads ω k v) (hk : 2 ≤ k) (hx : upper x < 15) (z : ℤ) (m t : Bool) :
    cash v (pay m t x z) = 3/2 * ((z:ℝ) * source ω m t x) := by
  cases m <;> cases t <;>
    simp [pay,quadrupole_eq ht hs hv hk hx,dipole_eq ht hs hv hk hx,source,factor,pol,base] <;>
    ring

theorem payout_eq (ht : TI ω) (hs : PointGroup.Symmetric ω)
    (hv : Reads ω k v) (hk : 2 ≤ k) (m t : Bool) {p : Wave} (hp : valid p) :
    cash v (payout m t p) = 3/2 * eval (source ω m t) p := by
  induction p with
  | nil => simp [payout]
  | cons z p ih =>
    rw [payout,List.flatMap_cons,← payout,cash_append,pay_eq ht hs hv hk (hp z List.mem_cons_self),
      ih (fun y hy => hp y (List.mem_cons_of_mem _ hy)),eval_cons,mul_add]

def shortOK (w b : ℕ) (m t : Bool) (p : Wave) :=
  decide (valid p) && Account.ok w b (payout m t p)

theorem short {m t : Bool} {u : ℕ} {a : List Wave} {p : Wave} {J : ℝ}
    (h : Minimizes J 1 ω) (ht : 0 ≤ 1+2*J) (hu : 0 ≤ -J)
    (hs : PointGroup.Symmetric ω) (hv : Reads ω k v) (hk : 2 ≤ k)
    (hp : approved m u a p = true)
    (hw : shortOK w b m t p = true) :
    0 ≤ (pack w b (payout m t p)).cost w b v := by
  simp only [shortOK,Bool.and_eq_true,decide_eq_true_eq] at hw
  rw [paid v hw.2,payout_eq h.1 hs hv hk _ _ hw.1]
  exact mul_nonneg (by norm_num) (north_pos h ht hu _ hp)

end Nematic.Mask
