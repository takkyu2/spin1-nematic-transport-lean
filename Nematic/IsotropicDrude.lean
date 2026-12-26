module

public import Nematic.Drude
public import Nematic.OrderRotation

/-!
# The optical constant of a rotation-invariant ground state
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Response

open Matrix
open scoped InnerProductSpace

open MeasureTheory OrderMean

theorem basis_unit (i : C) : ∑ j, basisDir i j^2 = 1 := by simp [basisDir,ite_pow]

/-- A Householder frame, with a separate identity case. -/
theorem frame_row {a : C → ℝ} (ha : ∑ i, a i^2 = 1) (i : C) :
    ∃ R : RMat, Frame R ∧ R i = a := by
  let v := fun j => basisDir i j - a j
  let d := 1-a i
  have hv : ∑ j, v j ^ 2 = 2*d := by
    simp only [v,sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,ha,basis_unit,
      ← Finset.mul_sum,mul_assoc]
    simp [basisDir,ite_mul,d]
    ring
  by_cases hd : d = 0
  · refine ⟨1,by simp [Frame],?_⟩
    funext j
    have h := Finset.single_le_sum (f:=fun k => v k^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    rw [hv,hd,mul_zero] at h
    have he : v j = 0 := by nlinarith
    have hh := sub_eq_zero.mp he
    rw [← hh]
    simp [Matrix.one_apply,basisDir,eq_comm]
  let R : RMat := of fun b c => (if b=c then 1 else 0) - (v b*v c/d)
  refine ⟨R,?_,?_⟩
  · ext b c
    have hh (x : C) : R x b * R x c =
        (if x=b then R x c else 0) - (if x=c then v x*v b/d else 0) +
          v x^2 * (v b * v c / d^2) := by
      simp only [R,of_apply]
      split_ifs <;> field_simp <;> ring
    rw [Matrix.mul_apply]
    simp only [transpose_apply,hh,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_ite_eq',
      Finset.mem_univ,ite_true,← Finset.sum_mul,hv,Matrix.one_apply]
    simp only [R,of_apply]
    field_simp; ring
  funext j
  have hi : v i = d := by simp [v,d,basisDir]
  rw [show R i j = basisDir i j - v i*v j/d by simp [R,basisDir,eq_comm],hi,
    mul_div_cancel_left₀ _ hd]
  exact sub_sub_cancel _ _

theorem change_gain {R : RMat} (hr : Frame R) {a : C → ℝ} (ha : ∑ j, a j^2 = 1)
    {i : C} (h : R i = a) (z : Axes) :
    gainAxis (basisDir i) (moveAxis hr z) = gainAxis a z := by
  rw [gainAxis,cross_sq,(moveAxis hr z).property.2,basis_unit,
    gainAxis,cross_sq,ha,z.property.2]
  simp [moveAxis,moved,basisDir,ite_mul,h]

variable {ω : State} {U : Ultrafilter ℕ} {μ : Measure Axes}

theorem gain_eq (h : TI ω) (hi : Isotropic ω) (hl : Law (joint U ω) μ)
    {a : C → ℝ} (ha : ∑ j, a j^2 = 1) (i : C) :
    directional (joint U ω) (basisDir i) = directional (joint U ω) a := by
  obtain ⟨R,hr,he⟩ := frame_row ha i
  rw [directional_law (hl.rotate h.1 hi hr),directional_law hl,
    integral_map (move_continuous hr).measurable.aemeasurable
      (gainAxis_continuous _).measurable.aestronglyMeasurable]
  simp_rw [change_gain hr ha he]

theorem gain_isotropic (h : TI ω) (hx : Expands U) (hi : Isotropic ω) (hl : Law (joint U ω) μ)
    {a : C → ℝ} (ha : ∑ j, a j^2 = 1) :
    directional (joint U ω) a = 10 * bA ω := by
  have he := gain_sum h hx hl
  simp only [gain_eq h hi hl ha,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul] at he
  norm_num [C] at he
  linarith

theorem isotropic_drude {J : ℝ} (hm : Minimizes J 1 ω) (ht : 0 ≤ 1+2*J) (hu : J < 0)
    (hi : Isotropic ω) (s : Sections J ω) {a : C → ℝ} (ha : ∑ i, a i^2 = 1)
    {e : Spatial} (he : UnitDir e) : 10*bA ω ≤ drude s a e := by
  have hx : Expands (Ultrafilter.of (atTop : Filter ℕ)) := Ultrafilter.of_le _
  have hj : Interior J 1 := ⟨by linarith,by linarith⟩
  obtain ⟨μ,hl⟩ := exists_law (mixture hx hm hj)
  rw [← gain_isotropic hm.1 hx hi hl ha]
  exact drude_direction hm ht hu hx s a he

end Nematic.Response
