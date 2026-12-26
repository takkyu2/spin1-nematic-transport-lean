module

public import Nematic.ColourLimit

/-!
# An exact finite angular average for the quadratic and cubic moments
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Loops

open Matrix


open OrderMean MeasureTheory

def ray : Fin 13 → C → ℝ :=
  ![![1,0,0],![0,1,0],![0,0,1],
    ![1,1,0],![1,-1,0],![1,0,1],![1,0,-1],![0,1,1],![0,1,-1],
    ![1,1,1],![1,1,-1],![1,-1,1],![1,-1,-1]]

def ratio : Fin 13 → ℝ :=
  ![2/21,2/21,2/21,8/105,8/105,8/105,8/105,8/105,8/105,9/140,9/140,9/140,9/140]

def sqLength (i : Fin 13) := ∑ j, ray i j ^ 2
def unitRay (i : Fin 13) (j : C) := ray i j / Real.sqrt (sqLength i)
def squareRay (i : Fin 13) (n : C → ℝ) :=
  (∑ j, ray i j * n j)^2 / sqLength i

theorem sqLength_pos (i : Fin 13) : 0 < sqLength i := by
  fin_cases i <;> norm_num [ray,sqLength,C,Fin.sum_univ_three]

theorem unitRay_unit (i : Fin 13) : ∑ j, unitRay i j ^ 2 = 1 := by
  simp only [unitRay,div_pow,← Finset.sum_div,Real.sq_sqrt (sqLength_pos i).le]
  exact div_self (sqLength_pos i).ne'

theorem squareRay_eq (i : Fin 13) (n : C → ℝ) :
    (∑ j, unitRay i j * n j)^2 = squareRay i n := by
  simp only [unitRay,div_mul_eq_mul_div,← Finset.sum_div,div_pow,
    Real.sq_sqrt (sqLength_pos i).le,squareRay]

def angular (q : ℕ) := if q = 2 then (4:ℝ)/45 else 16/945
def alongRay (q : ℕ) (i : Fin 13) (z : Axes) :=
  (z.val.1 * (squareRay i z.val.2 - 1/3))^q

theorem ratio_sum : ∑ i, ratio i = 1 := by norm_num [Fin.sum_univ_succ,ratio]

set_option maxHeartbeats 2300000 in
theorem design (q : ℕ) (hq : q = 2 ∨ q = 3) (n : C → ℝ) (t : ℝ)
    (ht : t = ∑ j, n j ^ 2) :
    (∑ i, ratio i * (squareRay i n - t/3)^q) = angular q * t^q := by
  rw [ht]
  norm_num [squareRay,sqLength,ray,ratio,C,Fin.sum_univ_three,Fin.sum_univ_succ]
  rcases hq with rfl|rfl <;> norm_num [angular] <;> ring

theorem pointwise (q : ℕ) (hq : q = 2 ∨ q = 3) (z : Axes) :
    (∑ i, ratio i * alongRay q i z) = angular q * z.val.1 ^ q := by
  have hh := design q hq z.val.2 1 z.property.2.symm
  rw [one_pow,mul_one] at hh
  rw [← hh,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by unfold alongRay; rw [mul_pow]; ring


variable {U : Ultrafilter ℕ} {J K : ℝ} {ω : State} {L : ℕ → ℕ}
  {μ : Measure Axes} {m : ∀ n, Table (Site (L n))}

theorem angular_integral (hu : Expands U) (hk : 0 < K) (ht : 0 ≤ K+2*J) (hj : 0 ≤ -J)
    (hl : Tendsto L atTop atTop) (he : ∀ n, Even (L n+3))
    (hm : ∀ n, Ground J K (torus (L n)).edges (m n))
    (hw : Tendsto (fun n w => m n (relabel (project (L n)) w)) atTop (𝓝 ω))
    (his : Isotropic ω) (hμ : Law (joint U ω) μ) (q : ℕ) (hq : q = 2 ∨ q = 3) :
    (∫ z, observablePower q z ∂μ) = angular q * ∫ z, z.val.1 ^ q ∂μ := by
  have := hμ.1
  have ho : Local ω := bulk_local (J:=J) (K:=K) ⟨L,hl,he,m,hm,hw⟩
  have hi (i : Fin 13) : Integrable (fun z => ratio i * alongRay q i z) μ :=
    (show Continuous (fun z => ratio i * alongRay q i z) by unfold alongRay squareRay; fun_prop
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ha (i : Fin 13) :
      (∫ z, alongRay q i z ∂μ) = ∫ z, observablePower q z ∂μ := by
    obtain ⟨R,hr,heq⟩ := Response.frame_row (unitRay_unit i) 0
    have hh := tendsto_nhds_unique
      (centered_limit hu hk ht hj hl he hm hw (hμ.rotate ho his hr) q 0)
      (centered_limit hu hk ht hj hl he hm hw hμ q 0)
    simp only [pow_zero,one_mul] at hh
    rw [integral_map (move_continuous hr).measurable.aemeasurable
      (obs_cont q).measurable.aestronglyMeasurable] at hh
    refine Eq.trans ?_ hh
    apply integral_congr_ae
    filter_upwards with z
    simp only [alongRay,observablePower,coord,moveAxis,moved,heq,← squareRay_eq]
    congr 1
    ring
  rw [← integral_const_mul]
  simp_rw [← pointwise q hq]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp_rw [integral_const_mul,ha,← Finset.sum_mul,ratio_sum,one_mul]


end Nematic.Loops
