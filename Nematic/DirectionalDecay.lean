module

public import Nematic.SpinTrace

/-!
# Uniform bounds for spin correlations along two independent axes
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Velocity

open NormedSpace
open scoped Matrix.Norms.L2Operator

open Response Patch Matrix

variable {ω : State} {J : ℝ} {a b : C → ℝ} {r : ℕ}
open RP

theorem direction_cost (ht : 0 ≤ 1+2*J) (hj : Interior J 1) (hm : Minimizes J 1 ω)
    (hr : 2 ≤ r) (x : Cell) (hx : 0 ≤ x.1) (he : (r:ℤ) ≤ 2*x.1+2) :
    RP.D ω (RP.reflect x-x) ≤ 5500/r := by
  let y := RP.reflect x-x
  have h : r ≤ separation y+1 := by
    simp [separation,y,RP.reflect]
    omega
  have h1 : 0 < separation y := by omega
  have h0 : y ≠ 0 := by rintro e; simp [e,separation] at h1
  apply (le_abs_self (RP.D ω y)).trans
  by_cases hh : r ≤ 35
  · apply (spin_equals hm.1.1 h0).2.trans
    rw [le_div_iff₀ (by positivity)]
    linarith only [show (r:ℝ) ≤ 35 by exact_mod_cast hh]
  apply (full_decay ht hj hm h1).trans
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [show (r:ℝ) ≤ separation y+1 by exact_mod_cast h,
    show (35:ℝ) < r by exact_mod_cast Nat.lt_of_not_le hh]

theorem dir_negative (ht : 0 ≤ 1+2*J) (hj : Interior J 1) (hm : Minimizes J 1 ω)
    (ha : ∑ i, a i ^ 2 = 1) (hb : ∑ i, b i ^ 2 = 1) (hr : 2 ≤ r) (z : ℤ) :
    ‖dir ω a b (-(r:ℤ),z)‖ ≤ 5500/r := by
  let x : Cell := (↑((r-1)/2),0)
  let y : Cell := (↑(r/2),z)
  have hx : 0 ≤ x.1 := Int.natCast_nonneg _
  have hy : 0 ≤ y.1 := Int.natCast_nonneg _
  have hp := directional_rp ht hj.1.le hm ha hb x y hx hy
  rw [show RP.reflect y-x = (-(r:ℤ),z) by ext <;> simp [x,y,RP.reflect];omega] at hp
  linarith only [hp,direction_cost ht hj hm hr x hx (by dsimp [x];omega),
    direction_cost ht hj hm hr y hy (by dsimp [y];omega)]

theorem dir_axis (ht : 0 ≤ 1+2*J) (hj : Interior J 1) (hm : Minimizes J 1 ω)
    (ha : ∑ i, a i ^ 2 = 1) (hb : ∑ i, b i ^ 2 = 1) {x : ℤ} (hx : 2 ≤ x.natAbs) (z : ℤ) :
    ‖dir ω a b (x,z)‖ ≤ 5500/x.natAbs := by
  rcases le_total x 0 with h|h
  · simpa [abs_of_nonpos h] using dir_negative ht hj hm ha hb hx z
  have hh : ((x,z):Cell) ≠ 0 := by simp; omega
  rw [(dir_swap hm.1 hh a b).1]
  simpa [abs_of_nonneg h] using dir_negative ht hj hm hb ha hx (-z)

theorem directional_decay : DirectionalDecay := by
  rintro J K hk hl hu ω h a b ha hb ⟨x,y⟩ hr
  obtain ⟨_,hm,ht,hj⟩ := normalized_ground hk hl hu h
  simp only [separation] at hr ⊢
  rcases le_total x.natAbs y.natAbs with hx|hx
  · rw [max_eq_right hx] at hr ⊢
    exact dir_axis ht hj (swap_min hm) ha hb hr x
  rw [max_eq_left hx] at hr ⊢
  exact dir_axis ht hj hm ha hb hr _

end Nematic.Velocity
