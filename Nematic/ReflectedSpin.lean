module

public import Nematic.ReflectionLaw
public import Nematic.PointGroup

/-!
# Reading the spin correlation in a bond-reflected state
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.RP

open Matrix
open scoped ComplexOrder MatrixOrder


open Packet
variable {ω : State} {u : ℝ}

def anti (x : Cell) (hx : 0 ≤ x.1) (a : Ind) (t : ℝ) : Packet where
  α := Bool
  s := Finset.univ
  c := fun b => if b then t else -t
  w := fun b => [(x,if b then a else a.swap)]
  ok := by simp [north,hx]

def D (ω : State) (z : Cell) := 6 * dCorr ω 0 z

theorem anti_id (h : TI ω) (x y : Cell) (hx : 0 ≤ x.1) (hy : 0 ≤ y.1) (s t : ℝ) :
    (∑ a : Ind, pairing ω (anti x hx a s) (anti y hy a t)) =
    2*s*t * D ω (reflect y - x) := by
  let f (a b : Ind) := (ω [(x,a),(reflect y,b)]).re
  have he : (∑ a : Ind, f a.swap a) = ∑ a : Ind, f a a.swap :=
    Mirror.sum_swap (fun a => f a a.swap)
  have hh (a : Ind) : pairing ω (anti x hx a s) (anti y hy a t) =
      s*t*f a a + s*(-t)*f a a.swap + ((-s)*t*f a.swap a + (-s)*(-t)*f a.swap a.swap) := by
    simp [pairing,anti,f]
  simp only [hh,Finset.sum_add_distrib,← Finset.mul_sum,he,Mirror.sum_swap (fun a => f a a)]
  rw [D,← h.ddiff x (reflect y)]
  simp only [dCorr,repaintMean,transMean,Fintype.sum_prod_type,f,Prod.swap_prod_mk]
  ring

theorem dipolar (ht : 0 ≤ 1-2*u) (hu : 0 ≤ u) (h : Minimizes (-u) 1 ω)
    (x y : Cell) (hx : 0 ≤ x.1) (hy : 0 ≤ y.1) :
    2 * |D ω (reflect y - x)| ≤ D ω (reflect x - x) + D ω (reflect y - y) := by
  have he (t : ℝ) := Finset.sum_le_sum (s:=Finset.univ) fun a : Ind => fun _ =>
    reflect_bound ht hu h (anti x hx a 1) (anti y hy a t)
  simp only [← Finset.mul_sum,Finset.sum_add_distrib,anti_id h.1] at he
  rcases le_total 0 (D ω (reflect y-x)) with hs|hs
  · rw [abs_of_nonneg hs]; linarith only [he 1]
  rw [abs_of_nonpos hs]; linarith only [he (-1)]

theorem D_neg (h : TI ω) (x : Cell) : D ω (-x) = D ω x := by
  have hh := PointGroup.gain_back h 1 0 x
  rw [gain_corr h.1,gain_corr h.1] at hh
  unfold D
  linarith only [hh]

theorem D_le (h : Local ω) (x : Cell) : D ω x ≤ 18 := by
  have h1 (a b : Ind) := (Complex.abs_re_le_norm _).trans (h.bound [(0,a),(x,b)])
  have hu : repaintMean ω 0 x ≤ ∑ _ : C, ∑ _ : C, (1:ℝ) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (abs_le.mp (h1 (i,j) (i,j))).2
  have hl : (∑ _ : C, ∑ _ : C, (-1:ℝ)) ≤ transMean ω 0 x :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (abs_le.mp (h1 (i,j) (j,i))).1
  norm_num [C] at hu hl
  unfold D dCorr
  linarith

end Nematic.RP
