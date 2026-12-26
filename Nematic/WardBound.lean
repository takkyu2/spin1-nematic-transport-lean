module

public import Nematic.LapSymbol
public import Nematic.WindowWard

/-!
# A source inequality at every positive imaginary frequency
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Response

open Matrix
open scoped InnerProductSpace


variable {J : ℝ} {ω : State} {S A : Mat} {ν : ℝ}
variable (hm : Minimizes J 1 ω) (ht : 0 ≤ 1+2*J) (hu : 0 ≤ -J) (s : Sections J ω)
include hm ht hu

theorem plane_ward (hs : Sᴴ = S) (ha : Aᴴ = A) (hr : ∀ i j, (A i j).im = 0)
    (e : Spatial) (p : ℝ) (hν : 0 < ν) :
    (lower ω S A * dispersion e p -
      (dispersion e p * (dispersion e p * symbol 1 e p (kernelAt J ω A 0))) / ν^2) / p^2 ≤
        planeCurve s S e p ν := by
  have hk : Short 1 (kernelAt J ω A 0) := short_kernel ht hu hm.1 A 0
  have hp := average_tendsto short_point.lap e p
  rw [point_symbol] at hp
  have ha' := average_tendsto hk.lap.lap e p
  rw [lap_symbol hk.lap,lap_symbol hk] at ha'
  exact le_of_tendsto_of_tendsto (((hp.const_mul _).sub (ha'.div_const _)).div_const _)
    ((plane_limit ht hu hm.1 s hs e p).2 _ hν)
    (Eventually.of_forall fun L => window_ward hm ht hu s hs ha hr e p L hν)

theorem optical_ward (a : C → ℝ) {e : Spatial} (he : UnitDir e)
    (ha : Aᴴ = A) (hr : ∀ i j, (A i j).im = 0) (hν : 0 < ν) :
    lower ω (generator a) A ≤ optical s a e ν := by
  have hc := correction_limit he (kernelAt J ω A 0)
  have hl := ((tangent_dispersion he).const_mul (lower ω (generator a) A)).sub (hc.div_const (ν^2))
  rw [zero_div,sub_zero,mul_one] at hl
  refine le_of_tendsto_of_tendsto hl ((optical_limit ht hu hm.1 s a e).2 _ hν)
    (Eventually.of_forall fun p => ?_)
  refine le_trans (le_of_eq ?_) (plane_ward hm ht hu s (generator_adj a) ha hr e p hν)
  ring

end Nematic.Response
