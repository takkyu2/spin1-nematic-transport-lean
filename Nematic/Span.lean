module

public import Nematic.West

/-!
# Interpolating two supporting planes with the difference of the stationary drifts
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Region

open Diagram


/-- The slope term left by the two commutators is a difference, evaluated on
the very same state. The term in the dipole nearest-neighbour entry cancels. -/
theorem between {t e c d a b x y z : ℝ}
    (he : 0 ≤ e) (ht : 0 ≤ t) (hu : t ≤ 1)
    (hl : 5*c ≤ x + t*e*a)
    (hr : 5*c + 3*e*d ≤ y + (t*e-e)*b)
    (hm : a-b ≤ z) :
    5*c + 3*(t*e)*d ≤ (1-t)*x + t*y + t*(1-t)*e*z := by
  have hs : 0 ≤ 1-t := by linarith
  linarith only [mul_le_mul_of_nonneg_left hl hs, mul_le_mul_of_nonneg_left hr ht,
    mul_le_mul_of_nonneg_left hm (mul_nonneg (mul_nonneg ht hs) he)]

/-- Positivity in a Bernstein basis with the binomial factors absorbed
into the coefficients. A constant strictly positive margin is kept. -/
theorem quartic {t l h x : ℝ} (hl : l ≤ t) (hh : t ≤ h)
    (a b c d e r : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (he : 0 ≤ e) (hr : 0 < r)
    (hx : x = a*(h-t)^4 + b*(h-t)^3*(t-l) + c*(h-t)^2*(t-l)^2 +
      d*(h-t)*(t-l)^3 + e*(t-l)^4 + r) :
    0 < x := by
  have hp := sub_nonneg.mpr hl
  have hq := sub_nonneg.mpr hh
  rw [hx]
  positivity


/-- Coarse one-sided bounds from the two star inequalities. -/
theorem dipole_box {e c d : ℝ} (he : 0 ≤ e) (ht : e ≤ 1/4)
    (hx : 5*c+3*d ≤ 7/6 ∧ 5*c-3*d ≤ 2/3)
    (hw : trial e ≤ 5*c+3*e*d) :
    4/125 ≤ d ∧ d ≤ 161/1000 := by
  unfold trial at hw
  constructor
  · by_contra! h
    linarith only [hw,hx.2,h,he,mul_le_mul_of_nonneg_left h.le he]
  · by_contra! h
    linarith only [hw,hx.1,h,ht,mul_nonneg (show 0 ≤ 1/4-e by linarith) (sub_nonneg.mpr h.le)]

theorem ends {x a b : ℝ} (h : 4/125 ≤ x ∧ x ≤ 161/1000)
    (hp : 0 < a + b*(4/125)) (hq : 0 < a + b*(161/1000)) :
    0 < a + b*x := by
  rcases le_total 0 b with hb|hb
  · linarith only [hp,mul_le_mul_of_nonneg_left h.1 hb]
  · linarith only [hq,mul_le_mul_of_nonpos_left h.2 hb]

def net (e g x y r a b d : ℝ) :=
  g - ((1-4*e)*x + 4*e*y + e*(1-4*e)*(r + a*g/5 + (b-3*e*a/5)*d))

/-- The correction is affine in the nearest-neighbour dipole entry, so
only the two ends of a fixed interval have to be checked. -/
theorem bridge_gap {e g x y r a b c d u v : ℝ} (he : 0 ≤ e) (ht : e ≤ 1/4)
    (hd : 4/125 ≤ d ∧ d ≤ 161/1000) (ha : a ≤ 1)
    (hx : 5*c ≤ x + e*u) (hy : 5*c + 3*(1/4)*d ≤ y + (e-1/4)*v)
    (hz : u-v ≤ r + a*c + b*d) (hg : g ≤ 5*c+3*e*d)
    (hp : 0 < net e g x y r a b (4/125)) (hq : 0 < net e g x y r a b (161/1000)) : False := by
  have hw : 0 ≤ e*(1-4*e) :=
    mul_nonneg he (by linarith)
  have hm : 0 ≤ 1-e*(1-4*e)*a/5 := by
    linarith only [ht,sq_nonneg e,mul_le_mul_of_nonneg_left ha hw]
  have hr := between (e:=1/4) (t:=4*e) (by norm_num)
    (by linarith) (by linarith) (by rw [show 4*e*(1/4)=e by ring]; exact hx)
    (by rw [show 4*e*(1/4)=e by ring]; exact hy) hz (a:=u) (b:=v) (x:=x) (y:=y) (c:=c) (d:=d)
  let A := net e g x y r a b 0
  let B := -e*(1-4*e)*(b-3*e*a/5)
  have hf (w : ℝ) : net e g x y r a b w = A + B*w := by unfold A B net; ring
  rw [hf] at hp hq
  have hz' := ends hd hp hq
  rw [← hf] at hz'
  unfold net at hz'
  linarith only [mul_le_mul_of_nonneg_left hg hm,hr,hz']

end Nematic.Region
