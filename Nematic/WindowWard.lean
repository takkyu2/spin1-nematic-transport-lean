module

public import Nematic.Contact
public import Nematic.Optical

/-!
# Window Ward bound for arbitrary real symmetric sources
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Response

open Matrix
open scoped InnerProductSpace


open SpinKubo Patch
variable {J : ℝ} {ω : State} {S A : Mat} {ν : ℝ}

def lower (ω : State) (S A : Mat) := 2 * torque ω S A - rSize A
def error (J : ℝ) (ω : State) (A : Mat) := lap (lap (kernelAt J ω A 0))

def testCurve (s : Sections J ω) (S : Mat) (F : Domain) (f : Cell → ℝ) (D : Domain) :=
  transform (weight (s D).E ((s D).a (probe F f (place S) D))) (squares (s D).E)

theorem test_ward (hm : Minimizes J 1 ω) (ht : 0 ≤ 1+2*J) (hu : 0 ≤ -J) (s : Sections J ω)
    (hs : Sᴴ = S) (ha : Aᴴ = A) (hr : ∀ i j, (A i j).im = 0)
    (F : Domain) (f : Cell → ℝ) (hν : 0 < ν) :
    ∀ᶠ D in (atTop : Filter Domain),
      lower ω S A * kernelForm F (lap point) f f -
        kernelForm F (error J ω A) f f / ν^2 ≤ testCurve s S F f D ν := by
  filter_upwards [contact hm.1 hs ha F f,diff_energy ht hu hm.1 A F f,
    (place_core A).diff.probe_mem F f,eventually_ge_atTop F] with D hc he hb hd
  have hB := discrete_source hd A f
  have b := hb
  rw [← hB] at b
  have hw := (s D).good.ward hm ht hu (neighborhood D) hr ha (mask F f D) (mask_zero hd f)
    b (probe F f (place S) D) hν
  have hh : (probe F f (diff (place A)) D)ᴴ = probe F f (diff (place A)) D := by
    rw [← hB]; exact source_herm _ _ ha
  have hst : Steady (rho D ω) (energy D J) (core D) := steady hm ht hu (neighborhood D)
  rw [number_excite hst (hm.1.1.rep _) (energy_adj _ _) hh hb] at he
  dsimp only at hw
  rw [hB,discrete_cost hd] at hw
  change 4*(moment (rho D ω) _).im - rSize A * _ -
      2*(moment (rho D ω) (excitation _ (energy D J))).re/ν^2 ≤ testCurve s S F f D ν at hw
  rw [he,show (4:ℝ) = 2*2 by norm_num,mul_assoc, hc] at hw
  unfold lower error
  linarith only [hw]

theorem finite_eq (s : Sections J ω) (S : Mat) (e : Spatial) (p : ℝ) (L : ℕ) (D : Domain) (ν : ℝ) :
    finite s S e p L D ν = (volume L)⁻¹ * (testCurve s S (square L) (wave e p) D ν +
      testCurve s S (square L) (sine e p) D ν) / p^2 := by
  simp only [finite,testCurve,transform,strengths,← Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem window_ward (hm : Minimizes J 1 ω) (ht : 0 ≤ 1+2*J) (hu : 0 ≤ -J) (s : Sections J ω)
    (hs : Sᴴ = S) (ha : Aᴴ = A) (hr : ∀ i j, (A i j).im = 0)
    (e : Spatial) (p : ℝ) (L : ℕ) (hν : 0 < ν) :
    (lower ω S A * average L e p (lap point) - average L e p (error J ω A) / ν^2) / p^2 ≤
      windowCurve s S e p L ν := by
  apply ge_of_tendsto ((window_limit ht hu hm.1 s hs e p L).2 ν hν)
  filter_upwards [test_ward hm ht hu s hs ha hr (square L) (wave e p) hν,
    test_ward hm ht hu s hs ha hr (square L) (sine e p) hν] with D hc hs'
  rw [finite_eq,average,average]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left (add_le_add hc hs')
    (inv_nonneg.mpr (volume_pos _).le))

end Nematic.Response
