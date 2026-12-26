module

public import Nematic.MirrorRoom
public import Nematic.MirrorTest

/-!
# Total weighted excitation tends to zero in a density minimizer
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.RP

open Matrix
open scoped ComplexOrder MatrixOrder


variable {u : ℝ} {ω : State}

def area (n : ℕ) := ∑ i, siteWeight n i ^ 2
def price (u : ℝ) (n : ℕ) := (pressure (-u) 1 - 2) * area n
def gap (u : ℝ) (n : ℕ) (m : Table (Room n)) :=
  price u n - yieldBound u (place n) (siteWeight n) m

theorem gap_nonneg (ht : 0 ≤ 1-2*u) (hu : 0 ≤ u) {n : ℕ}
    {ψ : Wave (Room n)} (h : mass ψ = 1) : 0 ≤ gap u n (pureMoments ψ) :=
  sub_nonneg.mpr (patch_upper ht hu _ _ _ h)

def cost (n : ℕ) (b : Bool) :=
  ∑ i, (bump n (place n i) - bump n (place n i + step b))^2

theorem cost_nn (n : ℕ) (b : Bool) : 0 ≤ cost n b := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem cost_zero (b : Bool) : Vanishes (fun n => cost n b) :=
  Vanishes.squeeze (f:=fun n : ℕ => 49 / (n+1:ℝ))
    (tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
    (fun n => cost_nn n _) (Eventually.of_forall fun n => capacity (place n) n b)

theorem shift_product (n : ℕ) (b : Bool) :
    ∑ i, siteWeight n i * bump n (place n i+step b) = area n - cost n b/2 := by
  have he := shift_sum n b
  unfold area cost
  simp only [sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum,
    siteWeight] at he ⊢
  linarith only [he]

theorem yield_row (h : TI ω) (u : ℝ) (n : ℕ) (b : Bool) (i : Room n) :
    (∑ j, if place n j = place n i + step b then siteWeight n i * siteWeight n j *
      yieldAt u (pull (place n) ω) i j else 0) =
    siteWeight n i * bump n (place n i + step b) * yieldAt u ω 0 (step b) := by
  have he (j) (he : place n j = place n i + step b) :
      yieldAt u (pull (place n) ω) i j = yieldAt u ω 0 (step b) := by
    change yieldAt u ω (place n i) (place n j) = _
    have hk := h.gain_shift (-u) 1 (place n i) 0 (step b)
    rw [add_zero] at hk
    rw [yieldAt,yieldAt,he,hk]
  by_cases hr : radius (place n i + step b) ≤ R n
  · obtain ⟨j,hj⟩ := in_room hr
    rw [Finset.sum_eq_single j]
    · rw [ite_eq_left hj,he j hj,show siteWeight n j = _ from congrArg (bump n) hj]
    · intro k _ hn
      exact ite_eq_right fun h => hn ((place n).injective (h.trans hj.symm))
    simp
  have hz := bump_zero (le_of_not_ge hr)
  rw [hz,mul_zero,zero_mul]
  refine Finset.sum_eq_zero fun j _ => ?_
  split
  · rename_i h
    rw [show siteWeight n j = bump n (place n j) from rfl,h,hz,mul_zero,zero_mul]
  rfl

theorem charge_id (h : Minimizes (-u) 1 ω) :
    ∑ b, yieldAt u ω 0 (step b) = pressure (-u) 1 - 2 := by
  have hh := h.pressure
  unfold densityEnergy at hh
  simp only [yieldAt,h.1.1.unit,Complex.one_re,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat]
  linarith

theorem gap_zero (h : Minimizes (-u) 1 ω) :
    Vanishes (fun n => gap u n (pull (place n) ω)) := by
  have hc (b) := (cost_zero b).mul (yieldAt u ω 0 (step b) / 2)
  refine (Vanishes.finite_sum (s:=Finset.univ)
    (F:=fun b n => yieldAt u ω 0 (step b) / 2 * cost n b) (fun b _ => hc b)).congr ?_
  filter_upwards with n
  simp only [gap,yieldBound,yield_row h.1,← Finset.sum_mul,shift_product,price,
    ← charge_id h]
  rw [Finset.sum_mul,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun b _ => by ring

end Nematic.RP
