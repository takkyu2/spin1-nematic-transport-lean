module

public import Nematic.ModeNorm
public import Nematic.Truncation

/-!
# Comparison of a spectral section with the truncated Heisenberg evolution
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Velocity

open NormedSpace
open scoped Matrix.Norms.L2Operator

open Response Patch Matrix


def phase (s e : ℝ) : ℂ := Complex.exp (((s*e:ℝ):ℂ) * Complex.I)
theorem phase_deriv (t s e : ℝ) :
    HasDerivAt (fun r => phase (t-r) e) (phase (t-s) e * (-e * Complex.I)) s := by
  have h := ((((hasDerivAt_id' s).const_sub t).mul_const e).ofReal_comp.mul_const Complex.I).cexp
  simpa [phase] using h

variable {X : Type} [Fintype X] {m : Table X} {S : X → Prop} {A B H K : Op X}
  {n : ℕ} {E : Fin n → ℝ} {a : Op X → Fin n → ℂ}

def wave (a : Op X → Fin n → ℂ) (E : Fin n → ℝ) (B A : Op X) (t : ℝ) :=
  ∑ i, conj (a B i) * (phase t (E i) * a A i)

theorem wave_bound (h : Modes m H S n E a) (hr : Rep m) (hn : m [] = 1)
    (B A : Op X) (t : ℝ) : ‖wave a E B A t‖ ≤ ‖B‖*‖A‖ := by
  apply (norm_sum_le ..).trans
  simp only [norm_mul,RCLike.norm_conj,phase,Complex.norm_exp_ofReal_mul_I,one_mul]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  apply (Finset.sum_mul_sq_le_sq_mul_sq ..).trans
  exact mul_le_mul (contracted h hr hn B) (contracted h hr hn A)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)

theorem wave_deriv (h : Modes m H S n E a) (K A B : Op X) (s t : ℝ)
    (ha : flow K A s ∈ interior S) :
    let F := flow K A s
    HasDerivAt (fun u => wave a E B (flow K A u) (t-u))
      (-Complex.I * wave a E B (delta H F-ad K F) (t-s)) s := by
  dsimp only
  unfold wave
  rw [Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro i _
  have hd := ((phase_deriv t s (E i)).mul
    (derivative h i (flow_deriv K A s))).const_mul (conj (a B i))
  have hs (c : ℂ) (F) : a (c • F) i = c * a F i := (readout h i).map_smul c F
  have he (P Q) : a (P-Q) i = a P i - a Q i := map_sub (readout h i) P Q
  convert hd using 1
  rw [hs,he,h.act _ ha]
  ring

theorem transported (h : Modes m H S n E a) (hr : Rep m) (hn : m [] = 1)
    (hb : B ∈ interior S) {t c : ℝ} (ht : 0 ≤ t)
    (hu : ∀ s, flow K A s ∈ interior S)
    (he : ∀ s ∈ Set.Icc 0 t, ‖delta H (flow K A s)-ad K (flow K A s)‖ ≤ c) :
    ‖moment m (Bᴴ * flow K A t) - wave a E B A t‖ ≤ ‖B‖ * c * t := by
  have hh := norm_image_sub_le_of_norm_deriv_le_segment' (a:=0) (b:=t)
    (f:=fun u => wave a E B (flow K A u) (t-u))
    (f':=fun s => -Complex.I * wave a E B (delta H (flow K A s)-ad K (flow K A s)) (t-s))
    (C:=‖B‖*c) (fun s _ => (wave_deriv h K A B s t (hu s)).hasDerivWithinAt) (by
      intro s hs
      rw [norm_mul,norm_neg,Complex.norm_I,one_mul]
      exact (wave_bound h hr hn ..).trans
        (mul_le_mul_of_nonneg_left (he s ⟨hs.1,hs.2.le⟩) (norm_nonneg _))) t ⟨ht,le_rfl⟩
  simpa [wave,phase,flow_zero,h.inner B hb] using hh

end Nematic.Velocity
