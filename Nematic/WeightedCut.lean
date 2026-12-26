module

public import Nematic.WeightedBond

/-!
# Reflection and duplication of a weighted coupling on the torus
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.RP

open Matrix
open scoped ComplexOrder MatrixOrder


open Mirror

variable {L : ℕ} {t u p δ : ℝ}

def dupL (a : Bool) (z : Site L) (f : Site L → ℝ) (x : Site L) :=
  if near a z x then f x else f (flip a z x)
def dupR (a : Bool) (z : Site L) (f : Site L → ℝ) (x : Site L) :=
  if near a z x then f (flip a z x) else f x

def lossAt (h : Even (L+3)) (a : Bool) (z : Site L) (t u p δ : ℝ)
    (ψ : Wave (Site L)) (f : Site L → ℝ) (x y : Site L) :=
  let d := line h a z
  charge t u p δ (d.first ψ) (dupL a z f) x y + charge t u p δ (d.second ψ) (dupR a z f) x y -
    2 * charge t u p δ ψ f x y

theorem loss_symm (h : Even (L+3)) (a : Bool) (z : Site L) (t u p δ : ℝ)
    (ψ : Wave (Site L)) (f : Site L → ℝ) (x y : Site L) :
    lossAt h a z t u p δ ψ f x y = lossAt h a z t u p δ ψ f y x := by
  simp only [lossAt,charge_comm t u p δ _ _ x y]

theorem across_bound (h : Even (L+3)) (a : Bool) (z : Site L)
    (ht : 0 ≤ t) (hu : 0 ≤ u) (p δ : ℝ) (ψ : Wave (Site L)) (f : Site L → ℝ) (x : Site L) :
    lossAt h a z t u p δ ψ f x (flip a z x) ≤ -2*δ*(f x - f (flip a z x))^2 := by
  have he (y) (hy : near a z y) :
      lossAt h a z t u p δ ψ f y (flip a z y) ≤ -2*δ*(f y - f (flip a z y))^2 := by
    have hw := weighted (line h a z) ht hu ψ ⟨y,hy⟩ (f y) (f (flip a z y))
    change (f y)^2 * bare t u _ y (flip a z y) + (f (flip a z y))^2 * bare t u _ y (flip a z y)
      ≤ 2*f y*f (flip a z y)*bare t u ψ y (flip a z y) at hw
    have hn := mt ((near_flip h a z y).mp) (not_not.mpr hy)
    simp only [lossAt,charge,dupL,dupR,ite_eq_left hy,ite_eq_right hn,flip_sq a z y]
    linarith only [hw]
  by_cases hx : near a z x
  · exact he _ hx
  have hh := he _ ((near_flip h a z x).mpr hx)
  rwa [flip_sq a z x,loss_symm,sub_sq_comm] at hh

theorem same_side (h : Even (L+3)) (a : Bool) (z : Site L)
    (t u p δ : ℝ) (ψ : Wave (Site L)) (f : Site L → ℝ) {x y : Site L}
    (hx : near a z x) (hy : near a z y) (he : x ≠ y) :
    lossAt h a z t u p δ ψ f x y + lossAt h a z t u p δ ψ f (flip a z x) (flip a z y) = 0 := by
  obtain ⟨h1,h2,h3,h4,_⟩ := (line h a z).inside t u ψ
    (i:=⟨x,hx⟩) (j:=⟨y,hy⟩) (fun e => he (congrArg Subtype.val e))
  have hn := mt ((near_flip h a z x).mp) (not_not.mpr hx)
  have hm := mt ((near_flip h a z y).mp) (not_not.mpr hy)
  simp only [lossAt,charge,dupL,dupR,ite_eq_left hx,ite_eq_left hy,ite_eq_right hn,ite_eq_right hm,
    flip_sq a z x,flip_sq a z y]
  have hl (i) : (line h a z).l i = i.val := rfl
  have hr (i) : (line h a z).r i = flip a z i.val := rfl
  simp only [hl,hr] at h1 h2 h3 h4
  rw [h1,h2,h3,h4]
  ring

theorem all_bonds (h : Even (L+3)) (a : Bool) (z : Site L)
    (ht : 0 ≤ t) (hu : 0 ≤ u) (p : ℝ) (hd : 0 < δ)
    (ψ : Wave (Site L)) (f : Site L → ℝ) (b : Bool) (x : Site L) :
    let y := x + project L (step b)
    let ℓ := lossAt h a z t u p δ ψ f
    ℓ x y + ℓ (flip a z x) (flip a z y) ≤ 0 := by
  let y := x + project L (step b)
  have hn : x ≠ y := neighbor_ne L x b
  dsimp only
  by_cases he : near a z x ↔ near a z y
  · by_cases hx : near a z x
    · exact (same_side h a z t u p δ ψ f hx (he.mp hx) hn).le
    have hh := same_side h a z t u p δ ψ f ((near_flip h a z x).mpr hx)
      ((near_flip h a z y).mpr (mt he.mpr hx)) ((flip_sq _ _).injective.ne hn)
    rw [flip_sq a z x,flip_sq a z y,add_comm] at hh
    exact hh.le
  have hh := across_bound h a z ht hu p δ ψ f x
  have ht' := congrArg (flip a z) (flip_cross h a b z x he)
  rw [flip_sq a z x] at ht'
  rw [flip_cross h a b z x he] at hh ⊢
  rw [← ht',loss_symm _ _ _ _ _ _ _ _ _ _ x]
  linarith only [hh,mul_nonneg hd.le (sq_nonneg (f x - f y))]

end Nematic.RP
