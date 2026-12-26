module

public import Nematic.Counting
public import Nematic.SpinDot

/-!
# Inverse-distance decay on the entire minimizing face
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Velocity

open NormedSpace
open scoped Matrix.Norms.L2Operator

open Response Patch Matrix

open OrderMean

variable {J : ℝ} {ω : State} {r : ℕ}

theorem extreme_bound (ht : 0 ≤ 1+2*J) (hj : Interior J 1)
    (hw : ω ∈ (face J 1).extremePoints ℝ) (hr : 0 < r) (z : ℤ) :
    |RP.D ω ((r:ℤ),z)| ≤ 5340/r := by
  rw [le_div_iff₀' (by positivity)]
  by_cases h : r < 512
  · have hm : Minimizes J 1 ω := hw.1
    have he := (spin_equals hm.1.1 (show ((r:ℤ),z) ≠ (0:Cell) by simp;omega)).2
    have he' : (r:ℝ) < 512 := by exact_mod_cast h
    nlinarith only [he',mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) r)]
  obtain ⟨R,hR,h0⟩ := diagonal hj hw
  let k := r/128
  let L := 32*k
  have hk : 4 ≤ k := by unfold k;omega
  have hv : Even L := ⟨16*k,by unfold L;omega⟩
  have hg : 4*L ≤ r ∧ r ≤ 5*L := by unfold L k;omega
  have hL : (0:ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hp := paired_lower hw.1 hj ht hR hv hg.1 z
  have hq : pairs L (tripleSum (turn R ω)) ≤ 534*(L:ℝ) := paired_upper hw ht hj.1.le hR h0 hk
  have hs : L * |RP.D ω ((r:ℤ),z)| ≤ 1068 := by
    apply le_of_mul_le_mul_left _ hL
    linarith only [hp,hq]
  have hf : (r:ℝ) ≤ 5*L := by exact_mod_cast hg.2
  apply (mul_le_mul_of_nonneg_right hf (abs_nonneg _)).trans
  linarith only [hs]

theorem D_linear (z : Cell) (a b : ℝ) (ω η : State) :
    RP.D (a • ω + b • η) z = a * RP.D ω z + b * RP.D η z := by
  simp only [RP.D,dCorr,repaintMean,transMean,Pi.add_apply,Pi.smul_apply,Complex.add_re,
    Complex.smul_re,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum]
  ring

theorem D_continuous (z : Cell) : Continuous (fun η => RP.D η z) := by
  unfold RP.D dCorr repaintMean transMean
  fun_prop

theorem directed (ht : 0 ≤ 1+2*J) (hj : Interior J 1) (hm : Minimizes J 1 ω)
    (hr : 0 < r) (z : ℤ) : |RP.D ω ((r:ℤ),z)| ≤ 5340/r := by
  let x : Cell := (r,z)
  let S : Set State := {η | |RP.D η x| ≤ 5340/r}
  have he : IsClosed S := isClosed_le (D_continuous _).abs continuous_const
  have hc : Convex ℝ S := by
    intro η hη ξ hξ a b ha hb hab
    change |RP.D (a • η + b • ξ) x| ≤ 5340/r
    rw [D_linear]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
    apply (add_le_add (mul_le_mul_of_nonneg_left hη ha)
      (mul_le_mul_of_nonneg_left hξ hb)).trans_eq
    rw [← add_mul,hab,one_mul]
  have h : ω ∈ face J 1 := hm
  rw [← closure_convexHull_extremePoints (face_compact J 1) (face_convex J 1)] at h
  exact closure_minimal (convexHull_min (fun _ hw => extreme_bound ht hj hw hr z) hc) he h

theorem directed_abs (ht : 0 ≤ 1+2*J) (hj : Interior J 1) (hm : Minimizes J 1 ω)
    {x z : ℤ} (hx : 0 < x.natAbs) : |RP.D ω (x,z)| ≤ 5340/x.natAbs := by
  by_cases hx' : 0 ≤ x
  · simpa [Int.natAbs_of_nonneg hx'] using directed ht hj hm hx z
  rw [← RP.D_neg hm.1,show -((x,z):Cell) = (((x.natAbs):ℤ),-z) by
    ext <;> simp [abs_of_neg (lt_of_not_ge hx')]]
  exact directed ht hj hm hx _

open PointGroup in
theorem swap_min (h : Minimizes J 1 ω) : Minimizes J 1 (reflect PointGroup.turn ω) := by
  refine ⟨reflect_mem h.1 (fun _ => rfl) (fun _ _ => rfl),fun η hη => ?_⟩
  simpa only [densityEnergy,gain_reflect,Fintype.sum_bool,
    show PointGroup.turn 0 = 0 by rfl,show PointGroup.turn (step false) = step true by rfl,
    show PointGroup.turn (step true) = step false by rfl,add_comm] using h.2 η hη

theorem full_decay (ht : 0 ≤ 1+2*J) (hj : Interior J 1) (hm : Minimizes J 1 ω)
    {x : Cell} (hx : 0 < separation x) : |RP.D ω x| ≤ 5340/separation x := by
  rcases x with ⟨a,b⟩
  change 0 < max a.natAbs b.natAbs at hx
  change _ ≤ (5340:ℝ)/(max a.natAbs b.natAbs:ℕ)
  rcases le_total a.natAbs b.natAbs with h|h
  · rw [max_eq_right h] at hx ⊢
    exact directed_abs ht hj (swap_min hm) (z:=a) hx
  rw [max_eq_left h] at hx ⊢
  exact directed_abs ht hj hm hx

end Nematic.Velocity
