module

public import Nematic.SpinPairs

/-!
# Bounding an arbitrary component by the spin trace
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Velocity

open NormedSpace
open scoped Matrix.Norms.L2Operator

open Response Patch Matrix


open RP Packet
variable {ω : State} {J : ℝ} {a b : C → ℝ}

theorem directional_rp (ht : 0 ≤ 1+2*J) (hu : 0 ≤ -J) (hm : Minimizes J 1 ω)
    (ha : ∑ i, a i ^ 2 = 1) (hb : ∑ i, b i ^ 2 = 1)
    (x y : Cell) (hx : 0 ≤ x.1) (hy : 0 ≤ y.1) :
    2 * ‖dir ω a b (RP.reflect y-x)‖ ≤ RP.D ω (RP.reflect x-x) + RP.D ω (RP.reflect y-y) := by
  have hmin : Minimizes (- -J) 1 ω := by simpa using hm
  have hz (p q : Cell) (hp : 0 ≤ p.1) (hq : 0 ≤ q.1) : RP.reflect q-p ≠ 0 := by
    intro he
    have he' := congrArg Prod.fst he
    simp [RP.reflect] at he'
    omega
  let u := RP.reflect x-x
  let v := RP.reflect y-y
  let z := RP.reflect y-x
  have h (t : ℝ) (i j : C) :
      2*(t*(a i*b j*coord ω z i j)) ≤ b j^2 * coord ω u i i +
        t^2 * a i^2 * coord ω v j j := by
    have hf := reflect_bound (by linarith : 0 ≤ 1-2*(-J)) hu hmin
      (anti x hx (i+2,i+1) (b j)) (anti y hy (j+2,j+1) (t*a i))
    rw [spin_pair hm.1,spin_pair hm.1,spin_pair hm.1] at hf
    unfold u v z
    linarith only [hf]
  have hl (t : ℝ) : 2*(t*(-(dir ω a b z).re)) ≤ RP.D ω u + t^2*RP.D ω v := by
    have hp := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
      Finset.sum_le_sum (s:=Finset.univ) fun j _ => h t i j
    rw [dir_sum hm.1.1,← coord_trace hm.1.1 (hz x x hx hx),← coord_trace hm.1.1 (hz y y hy hy)]
    simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,ha,hb,one_mul,
      mul_one] at hp
    exact hp
  rw [(dir_swap hm.1 (hz x y hx hy) a b).2]
  change 2 * |(dir ω a b z).re| ≤ RP.D ω u + RP.D ω v
  rcases le_total 0 (dir ω a b z).re with he|he
  · rw [abs_of_nonneg he];linarith only [hl (-1)]
  rw [abs_of_nonpos he];linarith only [hl 1]

end Nematic.Velocity
