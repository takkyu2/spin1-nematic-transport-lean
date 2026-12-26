module

public import Nematic.CrossCap

/-!
# Signed infrared estimate with a finite-window subtraction
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Spectral

open Finset

theorem loss_limit {P : Symbol} (hp : ∀ k, 0 ≤ P k) (h1 : P 1 = 0) :
    Tendsto (fun n => smooth^n * P) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨n,hn⟩ := smooth_tail (W:=P) (A:=0) (by simp [h1]) (half_pos hε)
  filter_upwards [eventually_ge_atTop n] with m hm
  rw [dist_zero_right]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply (ContinuousMap.norm_le _ (half_pos hε).le).mpr
  intro k
  rw [ContinuousMap.mul_apply,ContinuousMap.pow_apply,Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (pow_nonneg (smooth_range k).1 m) (hp k))]
  have he := hn k
  rw [ContinuousMap.zero_apply,sub_zero] at he
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (smooth_range k).1 (smooth_range k).2 hm) (hp k)).trans he.le

variable {a b w : Cov} {A B : Symbol} {S : Functional}

theorem Paired.high (h : Paired a w b) (ha : Series a A) (hb : Series b B)
    (hz : 0 ≤ A 1) (hw : Models w S) {P : Symbol}
    (ht : Trig P) (hp : ∀ k, P k ∈ Set.Icc (0:ℝ) 1) (h1 : P 1 = 0) :
    2 * S P ≤ green (A+B) := by
  have hi := (hw.cont.tendsto _).comp (loss_limit (fun k => (hp k).1) h1)
  rw [map_zero] at hi
  have htend := (tendsto_const_nhds (x:=S P)).sub hi
  rw [sub_zero] at htend
  apply le_of_tendsto' (htend.const_mul 2)
  intro n
  simpa only [sub_mul,one_mul,map_sub,Function.comp_apply] using h.discount ha hb hz hw ht hp n

def average (F : Finset Cell) (c : Cov) :=
  ((F.card:ℝ)^2)⁻¹ * ∑ x ∈ F, ∑ y ∈ F, c (x-y)

theorem Models.aperture (h : Models w S) (F : Finset Cell) :
    S (Spectral.aperture F) = average F w := by
  simp only [Spectral.aperture,poly,one_smul,average,map_smul,map_sum,h.cos,
    smul_eq_mul,neg_sub,← sum_div,sum_add_distrib]
  rw [sum_comm (f:=fun x y => w (y-x))]
  ring

theorem aperture_le {F : Finset Cell} (hF : F.Nonempty) (k : Zone) : aperture F k ≤ 1 := by
  have he : ∀ x, cs x k ≤ cs x 1 := fun x => by
    rw [cs_one]; exact (abs_le.mp (cs_bound x k)).2
  apply le_trans _ (aperture_one hF).le
  simp only [aperture,poly,one_smul,ContinuousMap.smul_apply,smul_eq_mul,
    ContinuousMap.sum_apply]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => sum_le_sum fun _ _ => he _)
    (by positivity)

theorem aperture_trig (F : Finset Cell) : Trig (aperture F) :=
  Trig.scale _ (Trig.sum _ fun _ _ => Trig.sum _ fun _ _ => Trig.scale _ (Trig.wave _))

theorem Paired.window (h : Paired a w b) (ha : Series a A) (hb : Series b B)
    (hz : 0 ≤ A 1) (hw : Models w S) {F : Finset Cell} (hF : F.Nonempty) :
    2 * (w 0 - average F w) ≤ green (A+B) := by
  have hp (k : Zone) : (1-aperture F : Symbol) k ∈ Set.Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (aperture_le hF k),sub_le_self _ (aperture_nn F k)⟩
  have he := h.high ha hb hz hw (Trig.one.sub (aperture_trig F)) hp
    (by simp [aperture_one hF])
  rwa [map_sub,hw.mass,hw.aperture] at he

end Nematic.Spectral
