module

public import Nematic.SpinNorm
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Every spectral coordinate is linear and the mode map is contractive
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Velocity

open NormedSpace
open scoped Matrix.Norms.L2Operator

open Response Patch Matrix


open scoped MatrixOrder ComplexOrder InnerProductSpace

variable {X : Type} [Fintype X] {S : X → Prop} {m : Table X} {F G H : Op X}
  {n : ℕ} {E : Fin n → ℝ} {a : Op X → Fin n → ℂ}

theorem state_bound (hr : Rep m) (hn : m [] = 1) (F : Op X) :
    (moment m (Fᴴ * F)).re ≤ ‖F‖^2 := by
  have hi := CStarAlgebra.star_mul_le_algebraMap_norm_sq F
  have he : algebraMap ℝ (Op X) (‖F‖^2) = ((‖F‖^2 : ℝ):ℂ) • (1:Op X) := by
    rw [Algebra.algebraMap_eq_smul_one]
    ext i j : 1
    simp [Complex.real_smul]
  rw [he,Matrix.star_eq_conjTranspose] at hi
  have hh := form_nn hr (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hi)) 1
  rw [form,conjTranspose_one,one_mul,mul_one,moment_sub,moment_smul,moment_one hr,hn,
    mul_one,Complex.sub_re,Complex.ofReal_re,sub_nonneg] at hh
  exact hh

theorem coordinate (h : Modes m H S n E a) (i : Fin n) :
    ∃ B ∈ interior S, ∀ G, a G i = moment m (Bᴴ*G) := by
  obtain ⟨B,hb,he⟩ := h.full (Pi.single i 1)
  refine ⟨B,hb,fun G => ?_⟩
  rw [h.inner B hb,he]
  simp [Pi.single_apply,ite_mul]

def readout (h : Modes m H S n E a) (i : Fin n) : Op X →ₗ[ℂ] ℂ where
  toFun G := a G i
  map_add' A B := by
    obtain ⟨_,_,he⟩ := coordinate h i
    simp only [he,Matrix.mul_add,moment_add]
  map_smul' c A := by
    obtain ⟨_,_,he⟩ := coordinate h i
    simp only [he,mul_smul_comm,moment_smul,smul_eq_mul,RingHom.id_apply]

theorem derivative (h : Modes m H S n E a) (i : Fin n) {f : ℝ → Op X} {B : Op X} {t : ℝ}
    (hf : HasDerivAt f B t) : HasDerivAt (fun s => a (f s) i) (a B i) t :=
  ((readout h i).toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hf

theorem projected (h : Modes m H S n E a) (hr : Rep m) (F : Op X) :
    (∑ i, ‖a F i‖^2) ≤ (moment m (Fᴴ*F)).re := by
  obtain ⟨G,hg,he⟩ := h.full (a F)
  have hh := hr.square (F-G)
  have hf : moment m (Fᴴ*G) = conj (moment m (Gᴴ*F)) := by rw [← hr.adj,conjTranspose_mul,
    conjTranspose_conjTranspose]
  rw [conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,moment_sub,moment_sub,
    moment_sub,hf,h.inner G hg,h.inner G hg,he] at hh
  simp only [Complex.sub_re,Complex.re_sum,Complex.conj_re,Complex.conj_mul',
    ← Complex.ofReal_pow,Complex.ofReal_re] at hh
  linarith

theorem contracted (h : Modes m H S n E a) (hr : Rep m) (hn : m [] = 1) (F : Op X) :
    (∑ i, ‖a F i‖^2) ≤ ‖F‖^2 := (projected h hr F).trans (state_bound hr hn F)

end Nematic.Velocity
