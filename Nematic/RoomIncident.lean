module

public import Nematic.RoomWall
public import Nematic.RoomPoint

/-!
# Evaluation of incident links by eventual inclusion in the half-box
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.RP

open Matrix
open scoped ComplexOrder MatrixOrder


variable {n : ℕ}

def rawPlane : Plane (fun n => Config (Half n)) := fun x i n => entry n x i
def lattice : Plane (fun n => Twice (Config (Half n))) := fun x i => doubleA (rawPlane x i)

theorem squares_split {V : Type} [AddCommMonoid V] (x y : Cell) (a : V) :
    (if Adj x y then a else 0) =
    (if y=x+step false then a else 0) + (((if y=x-step false then a else 0) +
      (if y=x+step true then a else 0)) + (if y=x-step true then a else 0)) := by
  simp only [Adj,step,ite_true,Bool.false_eq_true,ite_false,Prod.ext_iff,
    Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub]
  split_ifs <;> (first | omega | simp)

theorem point_sum (u : ℝ) (k : Half n) (y : Cell) :
    (∑ j : Half n, if j.val=y then two u k j + two u k j else 0) =
    if Adj k.val y then (bump n k.val*bump n y) •
      link u (unitOp k) (entry n y) else 0 := by
  by_cases hy : y ∈ region n
  · let i : Half n := ⟨y,hy⟩
    have he : entry n y = unitOp i := funext (entry_at i)
    rw [Finset.sum_eq_single i]
    · rw [he,ite_eq_left (show i.val=y from rfl)]
      unfold two
      change (if Adj k.val y then _ else _) + (if Adj k.val y then _ else _) = _
      split
      · rw [← add_smul,show bump n k.val*bump n i.val/2+bump n k.val*bump n i.val/2 =
          bump n k.val*bump n y by change _ = _*bump n i.val; ring]
      exact zero_add _
    · exact fun j _ h => ite_eq_right (fun e => h (Subtype.ext e))
    simp
  have he (j : Half n) : j.val ≠ y := fun e => hy (e ▸ j.property)
  simp [he,entry,hy,link,channel]

theorem point_limit (u : ℝ) {x y : Cell} (h : Adj x y) :
    ∀ᶠ n in atTop, ∀ k : Half n, k.val=x →
      (∑ j : Half n, if j.val=y then two u k j + two u k j else 0) =
        link u (rawPlane x) (rawPlane y) n := by
  filter_upwards [bump_limit x,bump_limit y] with n hx hy k hk
  have hh : entry n x = unitOp k := by rw [← hk]; exact funext (entry_at k)
  rw [point_sum,hk,ite_eq_left h,hx,hy,one_mul,one_smul]
  simp only [link,channel,Finset.sum_apply,Pi.mul_apply,Pi.add_apply,Pi.smul_apply,rawPlane,hh]

theorem incident_limit (u : ℝ) {x : Cell} (hx : 0 ≤ x.1) (a : Ind) :
    ∀ᶠ n in atTop, bracket (halfGain u n) (entry n x a) =
      bracket (incidentLinks u rawPlane x n) (entry n x a) := by
  filter_upwards [in_region_eventually hx,
    point_limit u (show Adj x (x+step false) from Or.inl rfl),
    point_limit u (show Adj x (x-step false) from Or.inr (Or.inl rfl)),
    point_limit u (show Adj x (x+step true) from Or.inr (Or.inr (Or.inl rfl))),
    point_limit u (show Adj x (x-step true) from Or.inr (Or.inr (Or.inr rfl)))]
    with n hn hp hm hh hv
  let k : Half n := ⟨x,hn⟩
  rw [show entry n x a = unitOp k a from entry_at k _,bracket_single]
  apply congrArg (fun A => bracket A (unitOp k a))
  have he (j : Half n) : (two u k j + two u k j) =
      if Adj x j.val then two u k j + two u k j else 0 := by
    split
    · rfl
    rename_i h
    simp [two,show k.val = x from rfl,h]
  conv_lhs => arg 2; ext j; rw [he j,squares_split]
  simp only [Finset.sum_add_distrib,hp k rfl,hm k rfl,hh k rfl,hv k rfl,
    incidentLinks,innerLinks,Pi.add_apply]
  simp only [link,channel,Finset.sum_apply,Pi.mul_apply,Pi.add_apply,Pi.smul_apply]

end Nematic.RP
