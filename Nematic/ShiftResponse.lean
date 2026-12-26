module

public import Nematic.Optical

/-!
# The shifted moment response equals the positive-frequency current correction
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Response

open Matrix
open scoped InnerProductSpace

open SpinKubo

def Shifted (m : ℕ → ℝ) (f : ℝ → ℝ) :=
  Fits (fun j => m (j+1)) (fun ν => ν^2 * (m 0 - f ν))

theorem shifted_atomic {ι : Type} [Fintype ι] {w t : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (ht : ∀ i, 0 ≤ t i) :
    Shifted (moments w t) (transform w t) := by
  let v (i : ι) := w i * t i
  have hm : (fun j => moments w t (j+1)) = moments v t := by
    funext j
    exact Finset.sum_congr rfl fun _ _ => by rw [pow_succ']; unfold v; ring
  have hf (ν : ℝ) (hν : 0 < ν) :
      ν^2 * (moments w t 0 - transform w t ν) = transform v t ν := by
    simp only [moments,pow_zero,mul_one,transform,← Finset.sum_sub_distrib,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := ht i
    unfold line v
    field_simp
    ring
  intro c hc ν hν n
  dsimp only
  rw [hf ν hν,hm]
  exact fits_discrete (fun i => mul_nonneg (hw i) (ht i)) ht c hc ν hν n

theorem shifted_limit {ι : Type} {l : Filter ι} [l.NeBot] {ma : ι → ℕ → ℝ}
    {fa : ι → ℝ → ℝ} {m : ℕ → ℝ} {f : ℝ → ℝ}
    (h : ∀ᶠ i in l, Shifted (ma i) (fa i))
    (hm : ∀ j, Tendsto (fun i => ma i j) l (𝓝 (m j)))
    (hf : ∀ ν, 0 < ν → Tendsto (fun i => fa i ν) l (𝓝 (f ν))) :
    Shifted m f :=
  fits_limit (ma:=fun i j => ma i (j+1)) (fa:=fun i ν => ν^2 * (ma i 0 - fa i ν))
    h (fun j => hm (j+1)) (fun ν hν => ((hm 0).sub (hf ν hν)).const_mul _)

theorem shifted_growth {m : ℕ → ℝ} (hg : Growth m) : Growth (fun j => m (j+1)) := by
  obtain ⟨K,A,hk,ha,hm⟩ := hg
  refine ⟨K*(2*A)^2,4*A,by positivity,by positivity,fun j => ?_⟩
  have h1 : (j:ℝ)+1 ≤ 2^j := by
    exact_mod_cast (Nat.lt_two_pow_self (n:=j) : j+1 ≤ 2^j)
  apply (hm _).trans
  push_cast
  calc
    _ ≤ K * (2*A*((j:ℝ)+1))^(2*(j+1)) := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by nlinarith) _) hk
    _ = K*(2*A)^2 * (((j:ℝ)+1)^2 * (2*A*((j:ℝ)+1))^(2*j)) := by
      rw [mul_add 2 j 1,pow_add]; ring
    _ ≤ K*(2*A)^2 * (((2:ℝ)^j)^2 * (2*A*((j:ℝ)+1))^(2*j)) := by gcongr
    _ = _ := by
      rw [← pow_mul,mul_comm j 2,← mul_pow,← mul_assoc (2:ℝ) (2*A)]
      ring

theorem shifted_optical {J : ℝ} {ω : State} (ht : 0 ≤ 1+2*J) (hu : 0 ≤ -J) (hw : TI ω)
    (s : Sections J ω) (a : C → ℝ) (e : Spatial) :
    Shifted (optic J ω a e) (optical s a e) := by
  have ha := generator_adj a
  refine shifted_limit (ma:=planeMoment J ω (generator a) e)
    (fa:=planeCurve s (generator a) e) ?_ (to_optic ht hu hw a e)
    (optical_limit ht hu hw s a e).2
  refine Eventually.of_forall fun p => shifted_limit (ma:=windowMoment J ω (generator a) e p)
    (fa:=windowCurve s (generator a) e p) ?_ (to_plane ht hu hw _ e p)
    (plane_limit ht hu hw s ha e p).2
  refine Eventually.of_forall fun L => shifted_limit
    (ma:=fun D => moments (strengths s (generator a) e p L D) (squares (s D).E))
    (fa:=finite s (generator a) e p L) ?_ ?_ (window_limit ht hu hw s ha e p L).2
  · exact Eventually.of_forall fun D =>
      shifted_atomic (strengths_nonneg s (generator a) e p L D) fun i => sq_nonneg ((s D).E i)
  intro j
  exact tendsto_const_nhds.congr' ((match_window ht hu hw s ha e p L j).mono fun _ he => he.symm)

end Nematic.Response
