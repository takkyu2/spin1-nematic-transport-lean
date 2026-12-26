module

public import Nematic.FullDecay
public import Nematic.Transport

/-!
# Explicit decay of the physical spin correlation at arbitrary coupling ratio
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Velocity

open NormedSpace
open scoped Matrix.Norms.L2Operator

open Response Patch Matrix

theorem quantitative {J K : ℝ} {ω : State} (hk : 0 < K) (hl : -1/2 ≤ J/K) (hu : J/K < 0)
    (h : Bulk J K ω ∨ Minimizes J K ω)
    {x : Cell} (hx : 0 < separation x) :
    ‖spinCorr ω x‖ ≤ min 2 ((5340:ℝ)/separation x) := by
  obtain ⟨_,hm,ht,hj⟩ := normalized_ground hk hl hu h
  have h0 : x ≠ 0 := by rintro rfl; simp [separation] at hx
  have he := spin_equals hm.1.1 h0
  rw [he.1,Complex.norm_real,Real.norm_eq_abs,abs_neg]
  exact le_min he.2 (full_decay ht hj hm hx)

theorem spin_decay : SpinDecay := by
  intro J K hk hl hu ω h x hx
  have hh := quantitative hk hl hu h (x:=x) (by omega)
  exact hh.trans ((min_le_right ..).trans (div_le_div_of_nonneg_right
    (by norm_num : (5340:ℝ) ≤ 5500) (Nat.cast_nonneg _)))

end Nematic.Velocity
