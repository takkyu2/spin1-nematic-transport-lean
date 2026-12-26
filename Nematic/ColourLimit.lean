module

public import Nematic.WindowLimit
public import Nematic.IsotropicDrude

/-!
# Centred slice moments as central order moments
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Loops

open Matrix


open OrderMean MeasureTheory

variable {U : Ultrafilter ℕ} {J K : ℝ} {ω : State} {L : ℕ → ℕ}
  {μ : Measure Axes} {m : ∀ n, Table (Site (L n))}

theorem projector_entry {X : Type} (x : X) (σ τ : Config X) :
    unitOp x (0,0) σ τ = if σ = τ then (if σ x = 0 then 1 else 0) else 0 := by
  by_cases h : σ x = 0
  · have he : Function.update σ x 0 = σ := by rw [← h,Function.update_eq_self]
    simp [unitOp,h,he,eq_comm]
  simp [unitOp,h]

theorem Z_raw (M : ℕ) : Z (Site M) = raw M - ((1/3:ℝ):ℂ) • (1 : Op (Site M)) := by
  ext σ τ : 1
  by_cases h : σ = τ
  · subst τ
    have hc : (M:ℂ)+3 ≠ 0 := by exact_mod_cast (show M+3 ≠ 0 by omega)
    simp [Z,observable,colour,raw,volume,Matrix.sum_apply,projector_entry,
      Finset.sum_sub_distrib]
    field_simp
  simp [Z,raw,Matrix.sum_apply,projector_entry,h]

def coord (z : Axes) : ℝ := (1-z.val.1)/3 + z.val.1 * z.val.2 0 * z.val.2 0

theorem coord_cont : Continuous coord := by unfold coord; fun_prop

theorem raw_power (hl : Law (joint U ω) μ) (r : ℕ) :
    (joint U ω [] (List.replicate r (0,0))).re = ∫ z, coord z ^ r ∂μ := by
  rw [hl.2]
  simp only [mon,List.map_replicate,List.prod_replicate,axis,ite_true,← Complex.ofReal_pow,
    Complex.ofReal_re,coord]

def observablePower (q : ℕ) (z : Axes) := (coord z - 1/3)^q

theorem obs_cont (q : ℕ) : Continuous (observablePower q) :=
  (coord_cont.sub continuous_const).pow _

theorem centered_limit (hu : Expands U) (hk : 0 < K) (ht : 0 ≤ K+2*J) (hj : 0 ≤ -J)
    (hl : Tendsto L atTop atTop) (he : ∀ n, Even (L n+3))
    (hm : ∀ n, Ground J K (torus (L n)).edges (m n))
    (hw : Tendsto (fun n w => m n (relabel (project (L n)) w)) atTop (𝓝 ω))
    (hμ : Law (joint U ω) μ) (q r : ℕ) :
    Tendsto (fun n => (moment (m n) (raw (L n) ^ r * Z (Site (L n)) ^ q)).re) atTop
      (𝓝 (∫ z, coord z ^ r * observablePower q z ∂μ)) := by
  have := hμ.1
  induction q generalizing r with
  | zero =>
    have h := mixed_limit hu hk ht hj hl he hm hw [] r
    rw [raw_power hμ] at h
    simpa only [mixed,relabel_nil,wordOp_nil,one_mul,observablePower,pow_zero,mul_one] using h
  | succ q ih =>
    have hi (s : ℕ) : Integrable (fun z => coord z^s * observablePower q z) μ :=
      ((coord_cont.pow _).mul (obs_cont q)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have ha (M : ℕ) (g : Table (Site M)) :
        (moment g (raw M ^ r * Z (Site M) ^ (q+1))).re =
          (moment g (raw M ^ (r+1) * Z (Site M)^q)).re -
          (1/3:ℝ) * (moment g (raw M ^ r * Z (Site M)^q)).re := by
      rw [pow_succ',← Matrix.mul_assoc,pow_succ (raw M)]
      conv => lhs; arg 1; arg 2; lhs; rhs; rw [Z_raw]
      rw [Matrix.mul_sub,mul_smul_comm,mul_one,Matrix.sub_mul,smul_mul_assoc,moment_sub,
        moment_smul,Complex.sub_re,Complex.re_ofReal_mul]
    have hb (z) : coord z ^ r * observablePower (q+1) z =
        coord z ^ (r+1) * observablePower q z - 1/3 * (coord z ^ r * observablePower q z) := by
      unfold observablePower; ring
    simp_rw [ha,hb]
    rw [integral_sub (hi _) ((hi _).const_mul _),integral_const_mul]
    exact (ih (r+1)).sub ((ih r).const_mul (1/3))

end Nematic.Loops
