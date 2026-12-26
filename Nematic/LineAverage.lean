module

public import Nematic.Thicken
public import Nematic.Weights

/-!
# A bound on the low energy content of a line segment
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Velocity

open NormedSpace
open scoped Matrix.Norms.L2Operator

open Response Patch Matrix

variable {D F G : Domain} {J : ℝ} {ω : State} {A : Mat} {n L k r : ℕ} {T : ℝ}

theorem sheet_mass (h : TI ω) (b : BasisOn J ω D) (ha : Probe A) (hL : 0 < L) (hk : 0 < k)
    (z : Cell) (hf : shift (rect L k) z ⊆ D) :
    mass2 (sheet b A L k z) = (L:ℝ)^2 * variance ω A (rect L k) := by
  rw [← var_shift h A _ z,var_value h.1 b ha hf,shift_card,rect_card,Nat.cast_mul]
  have he (v : Fin b.n → ℂ) : mass2 ((k:ℝ)⁻¹ • v) = ((k:ℝ)⁻¹)^2 * mass2 v := by
    simp [mass2,Finset.mul_sum,mul_pow]
  rw [sheet,he]
  field_simp

def watch (L : ℕ) := (L:ℝ) / 128

theorem cut_cost (hL : 0 < L) (b : BasisOn J ω D) (v : Fin b.n → ℂ) :
    L * (power b.E (weighted b (watch L) v) + 1/L * mass2 (weighted b (watch L) v)) ≤
      515*tally b (watch L) v := by
  have ht : 0 ≤ watch L := by unfold watch; positivity
  have he := mass_weighted b ht v
  have hf := power_weighted b ht v
  rw [mul_add,← mul_assoc (L:ℝ) (1/_),← mul_div_assoc,mul_one,div_self (by positivity),one_mul]
  unfold watch at *
  linarith only [he,hf]

variable (hm : Minimizes J 1 ω) (ht : 0 ≤ 1+2*J) (hu : 0 ≤ -J) (ha : Probe A)
include hm ht hu ha

theorem peel (hL : 0 < L) (hk : 0 < k) (z : Cell) :
    ∀ᶠ D in (atTop : Filter Domain), ∀ b : BasisOn J ω D,
      tally b (watch L) (strip b A L z - sheet b A L k z) ≤ 515*k := by
  filter_upwards [gradient hm ht hu ha (ribbon L k z) (1/L) (by positivity)] with D hg b
  let v := strip b A L z - sheet b A L k z
  let f := weighted b (watch L) v
  have he : tally b (watch L) v ^ 2 ≤ 515*k * tally b (watch L) v := by
    rw [← dot_weighted]
    apply (dot_sheet_sq b A L hk z f).trans
    rw [dot_weighted]
    apply (mul_le_mul_of_nonneg_left (hg b f) (by positivity : 0 ≤ (L:ℝ) * k)).trans
    rw [mul_comm (L:ℝ),mul_assoc]
    exact (mul_le_mul_of_nonneg_left (cut_cost hL b v) (by positivity : (0:ℝ) ≤ k)).trans_eq
      (by ring)
  change tally b (watch L) v ≤ _
  by_contra! hh
  exact (not_lt_of_ge he) (by rw [sq];exact mul_lt_mul_of_pos_right hh (lt_trans (by positivity) hh))

theorem strip_bound (hc : Clear ω A) (hk : 0 < k) (z : Cell) :
    ∀ᶠ D in (atTop : Filter Domain), ∀ b : BasisOn J ω D,
      tally b (watch (32*k)) (strip b A (32*k) z) ≤ 177*(32*k:ℕ) := by
  let L := 32*k
  have hL : 0 < L := by unfold L; positivity
  filter_upwards [peel hm ht hu ha hL hk z,eventually_ge_atTop (shift (rect L k) z)]
    with D he hf b
  have hh := tally_le b (T:=watch L) (by unfold watch; positivity) (sheet b A L k z)
  rw [sheet_mass hm.1 b ha hL hk z hf] at hh
  have hv : variance ω A (rect L k) ≤ 28/L := by
    simpa [L] using thin_bound hm ht hu ha hc hk
  have hs : (L:ℝ)^2 * variance ω A (rect L k) ≤ 28 * L :=
    (mul_le_mul_of_nonneg_left hv (sq_nonneg _)).trans_eq (by field_simp)
  apply (tally_split b (watch L) (strip b A L z) (sheet b A L k z)).trans
  have hcast : (L:ℝ) = 32*k := by simp [L]
  change _ ≤ 177*(L:ℝ)
  linarith only [he b,hh,hs,hcast,Nat.cast_nonneg (α:=ℝ) k]

end Nematic.Velocity
