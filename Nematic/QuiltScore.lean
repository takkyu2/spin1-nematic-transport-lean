module

public import Nematic.QuiltPort
public import Nematic.CrateBilinear

/-!
# Evaluation of the transfer energy by small integer products
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Quilt

open Strip

open Crate Crate.Shape


namespace Book

def cost (V : Book) (S : Seam) (d : ℤ) (j : Phase) (a : Bool) (s t : Ind) : ℤ :=
  if a then
    if j=3 then Pack.path (V.border true) (S.slot (first (.inr true) s)) V.body
      (S.slot (first (.inl true) t)) (V.border false)
    else Pack.bilinear (V.border true) (S.slot (second (which j) (which (j+1)) s t))
      (V.border false) * (S.N*d)
  else Pack.plaquette (V.across true).foldLegs (S.slot (first (which j) s))
    (S.slot (first (which j) t)) (V.across false).foldLegs * d

variable {D : Type} [Fintype D] [Shape D] {P : Bank D} {V : Book} {S : Seam}

theorem price_eq (h : V.Valid P) (hw : 0 < S.V.width) (j : Phase) (a : Bool) (s t : Ind) :
    V.cost S P.band.den j a s t = P.band.price S.gate j a s t := by
  simp only [cost,Band.price,Pack.path_eq,Pack.bilinear_eq,Pack.plaquette_eq,
    h.1,h.2.1,h.2.2,S.slot_eq hw,Band.inner,Band.along,Band.bridge]
  rfl

def item (V : Book) (S : Seam) (d : ℤ) (j : Phase) (a f : Bool) (s : Ind) : ℤ :=
  V.cost S d j a s (if f then s.swap else s)

def addBill (B : Phase → Bool → Bool → Ind → ℤ) (f : Bool) : ℤ :=
  total (fun j => total (fun s => B j true f s) + total (fun s => B j false f s))

variable [Pick D]

def denom (P : Bank D) := total (fun a => P.r.get a * P.r.get a) * P.N * P.N

theorem denom_eq (P : Bank D) : denom P = P.band.den := by
  rw [denom,total_eq]
  rfl

theorem bill_eq {B : Phase → Bool → Bool → Ind → ℤ}
    (h : V.Valid P) (hw : 0 < S.V.width)
    (hb : ∀ j a f s, B j a f s = V.item S (denom P) j a f s) (f : Bool) :
    addBill B f = P.band.sum S.gate f := by
  simp only [addBill,total_eq,hb,item,denom_eq,price_eq h hw,Band.sum]
  simp only [Fintype.sum_bool,Fintype.sum_prod_type,Prod.swap_prod_mk]

structure Claim where
  b : ℤ
  t : ℤ
  y : ℤ

def invoice (B : Phase → Bool → Bool → Ind → ℤ) (d g : ℤ) (u : Claim) :=
  let n := g*g*(d*d*d)
  let t := addBill B true
  let p := addBill B false
  decide (0 < u.b) && decide (48*u.t*n ≤ u.b*(3*t+3*p-16*n)) &&
    decide (16*u.y*n ≤ u.b*(p-t))

theorem enough {B : Phase → Bool → Bool → Ind → ℤ} {u : Claim}
    (h : V.Valid P) (hs : S.test = true)
    (hb : ∀ j a f s, B j a f s = V.item S (denom P) j a f s)
    (hc : invoice B (denom P) S.N u = true) :
    0 < u.b ∧ P.band.Enough S.gate u.b u.t u.y := by
  simp only [invoice,Bool.and_eq_true,decide_eq_true_eq,bill_eq h (Seam.checked hs).1 hb,
    denom_eq] at hc
  exact ⟨hc.1.1,hc.1.2,hc.2⟩

theorem grant {B : Phase → Bool → Bool → Ind → ℤ} {u : Claim}
    (he : P.band.Exact) (h : V.Valid P) (hs : S.test = true)
    (hb : ∀ j a f s, B j a f s = V.item S (denom P) j a f s)
    (hc : invoice B (denom P) S.N u = true)
    {J : ℝ} (hj : 0 ≤ 1+2*J) {ω : State} (hm : Minimizes J 1 ω)
    (hx : PointGroup.Symmetric ω) :
    (u.t:ℝ)/u.b + (1+2*J)*(u.y/u.b) ≤ 5*cBond ω false + 3*(1+2*J)*dBond ω false := by
  obtain ⟨hq,hc⟩ := enough h hs hb hc
  exact Band.lower he (Seam.checked hs).2 hq hc hj hm hx

end Book
end Nematic.Quilt
