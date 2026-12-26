module

public import Nematic.Pairing
public import Nematic.Continuity
public import Nematic.OpticalMoments

/-!
# Summation by parts for the current divergence
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Response

open Matrix
open scoped InnerProductSpace

def fieldDiff (T : Bool → Fields) (b : Bool) : Fields := fun D x =>
  T b D x - T b D (x-step b)

theorem diff_known {T : Bool → Fields} (h : ∀ b, Known (T b)) (b : Bool) :
    Known (fieldDiff T b) := by
  unfold fieldDiff
  simpa only [sub_eq_add_neg] using (h b).sub ((h b).shift (-(step b)))

theorem div_blend (T : Bool → Fields) :
    divergence T = blend (fun _ => 1) (fieldDiff T) := by
  funext D z
  simp [divergence,blend,fieldDiff]

theorem div_evolved (J : ℝ) (T : Bool → Fields) (k : ℕ) :
    evolved J k (divergence T) = divergence (fun b => evolved J k (T b)) := by
  funext D z
  simp only [divergence,evolved,map_sum,map_sub]

variable {ω : State} {V : Fields} {T U : Bool → Fields}

theorem sum_shift {c : Cell → ℝ} (hc : Function.HasFiniteSupport c) (f : Cell → ℝ) (v : Cell) :
    (∑ᶠ z, f z * (c z - c (z+v))) = ∑ᶠ z, (f z - f (z-v)) * c z := by
  have hx : Function.HasFiniteSupport (fun z => c (z+v)) :=
    hc.comp_of_injective (Equiv.addRight v).injective
  simp only [mul_sub,sub_mul]
  erw [finsum_sub_distrib (hc.mul_right f) (hx.mul_right f),
    finsum_sub_distrib (hc.mul_right f) (hc.mul_right (fun z => f (z-v)))]
  congr 1
  exact finsum_eq_of_bijective _ (Equiv.addRight v).bijective (fun z => by simp)

theorem pair_diff_left (hw : TI ω) (ht : ∀ b, Known (T b)) (hv : Known V)
    (b : Bool) (f : Cell → ℝ) :
    pairSum ω (fieldDiff T b) V f =
      pairSum ω (T b) V (fun z => f z - f (z + step b)) := by
  let c := corr ω (T b) V
  have hc : Kernel ω (fieldDiff T b) V (fun z => c z - c (z + -step b)) := by
    intro x y
    filter_upwards [(ht b).kernel hv hw x y,(ht b).kernel hv hw (x-step b) y] with D h1 h2
    rw [fieldDiff,show x-y + -step b = x-step b-y by abel,← show number _ _ _ = c _ from h1,
      ← show number _ _ _ = c _ from h2]
    simp only [number,delta_apply,Matrix.sub_mul,Matrix.mul_sub,moment_sub,Complex.sub_re]
    ring
  rw [pair_eq hc,sum_shift ((ht b).support hv hw)]
  simp only [sub_neg_eq_add,pairSum]

theorem pair_diff_right (hw : TI ω) (hv : Known V) (hu : ∀ b, Known (U b))
    (b : Bool) (f : Cell → ℝ) :
    pairSum ω V (fieldDiff U b) f =
      pairSum ω V (U b) (fun z => f z - f (z - step b)) := by
  let c := corr ω V (U b)
  have hc : Kernel ω V (fieldDiff U b) (fun z => c z - c (z + step b)) := by
    intro x y
    filter_upwards [hv.kernel (hu b) hw x y,hv.kernel (hu b) hw x (y-step b)] with D h1 h2
    rw [fieldDiff,show x-y + step b = x-(y-step b) by abel,← show number _ _ _ = c _ from h1,
      ← show number _ _ _ = c _ from h2]
    rw [number,map_sub,moment_sub,Complex.sub_re]; rfl
  rw [pair_eq hc,sum_shift (hv.support (hu b) hw)]
  rfl

theorem coord_add (e : Spatial) (z y : Cell) : coord e (z+y) = coord e z + coord e y := by
  simp [coord]; ring

theorem pair_div (hw : TI ω) (ht : ∀ b, Known (T b)) (hu : ∀ b, Known (U b)) (e : Spatial) :
    pairSum ω (divergence T) (divergence U) (curvature e) =
      pairSum ω (blend (axisWeight e) T) (blend (axisWeight e) U) (fun _ => 1) := by
  rw [div_blend,div_blend,pair_blend hw (diff_known ht) (diff_known hu),pair_blend hw ht hu]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [pair_diff_left hw ht (diff_known hu j),pair_diff_right hw (ht i) hu,one_mul,one_mul,
    pairSum,pairSum,mul_finsum]
  apply finsum_congr
  intro z
  simp only [curvature,coord_add,coord_sub,axisWeight]
  ring

end Nematic.Response
