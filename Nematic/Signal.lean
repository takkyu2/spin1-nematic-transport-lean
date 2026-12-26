module

public import Nematic.Evolution

/-!
# Lieb–Robinson estimate for a graph of overlapping interactions
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Velocity

open NormedSpace
open scoped Matrix.Norms.L2Operator


variable {V α : Type} [CStarAlgebra V]

theorem pi_deriv {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → ι → E} {f' : ι → E} {t : ℝ}
    (h : ∀ i, HasDerivAt (fun s => f s i) (f' i) t) : HasDerivAt f f' t := by
  have hh := (hasFDerivAt_pi (φ:=fun i s => f s i) (φ':=fun i =>
    ContinuousLinearMap.toSpanSingleton ℝ (f' i))).mpr (fun i => (h i).hasFDerivAt)
  simpa using hh.hasDerivAt

def pulse (H A K B : V) (t : ℝ) := flow (-K) (ad A (flow H B t)) t

theorem pulse_deriv {K A : V} (hk : Commute A K) (H B : V) (t : ℝ) :
    HasDerivAt (pulse H A K B)
      (flow (-K) (Complex.I • ad A (ad (H-K) (flow H B t))) t) t := by
  have hd := flow_deriv H B t
  have hh := moving ((hd.const_mul A).fun_sub (hd.mul_const A)) K
  rw [← ad_diff hk]
  unfold pulse
  simpa only [ad,mul_smul_comm,smul_mul_assoc,← smul_sub] using hh

theorem adjoint_sum {f : α → V} {s : Finset α} (h : ∀ i ∈ s, IsSelfAdjoint (f i)) :
    IsSelfAdjoint (∑ i ∈ s, f i) := by
  rw [IsSelfAdjoint,star_sum]
  exact Finset.sum_congr rfl fun i hi => (h i hi).star_eq

theorem ad_sum (f : α → V) (s : Finset α) (A : V) :
    ad (∑ i ∈ s, f i) A = ∑ i ∈ s, ad (f i) A := by
  simp [ad,Finset.sum_mul,Finset.mul_sum,Finset.sum_sub_distrib]

structure Net (V α : Type) [CStarAlgebra V] where
  E : Finset α
  term : α → V
  H : V
  halo : α → Finset α
  w : α → ℝ
  hn : ∀ i ∈ E, ‖term i‖ ≤ 3
  hw : ∀ i ∈ E, 0 ≤ w i
  touch : ∀ i ∈ E, halo i ⊆ E
  bound : ∀ i ∈ E, (halo i).card ≤ 8
  rate : ∀ i ∈ E, ∀ j ∈ halo i, w i ≤ 2 * w j
  outside : ∀ i ∈ E, IsSelfAdjoint (H-∑ j ∈ halo i, term j) ∧
    Commute (term i) (H-∑ j ∈ halo i, term j)

namespace Net
variable (g : Net V α)

def rest (i : α) := g.H - ∑ j ∈ g.halo i, g.term j
def path (B : V) (t : ℝ) (i : ↥g.E) :=
  g.w i • pulse g.H (g.term i) (g.rest i) B t
def speed (B : V) (t : ℝ) (i : ↥g.E) :=
  g.w i • flow (-g.rest i) (Complex.I • ad (g.term i)
    (ad (g.H-g.rest i) (flow g.H B t))) t

theorem diff (B : V) (t : ℝ) : HasDerivAt (g.path B) (g.speed B t) t :=
  pi_deriv fun i => (pulse_deriv (g.outside i i.property).2 g.H B t).const_smul (g.w i)

theorem value (B : V) (t : ℝ) (i : ↥g.E) :
    ‖g.path B t i‖ = g.w i * ‖ad (g.term i) (flow g.H B t)‖ := by
  rw [path,norm_smul,Real.norm_eq_abs,abs_of_nonneg (g.hw _ i.property),pulse,
    norm_flow (H := -g.rest i) (g.outside _ i.property).1.neg]

theorem near_bound (B : V) (t : ℝ) (i : ↥g.E) :
    g.w i * ‖ad (g.H-g.rest i) (flow g.H B t)‖ ≤ 16 * ‖g.path B t‖ := by
  rw [rest,sub_sub_cancel,ad_sum]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le ..) (g.hw _ i.property)).trans
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ _j ∈ g.halo i, 2 * ‖g.path B t‖ := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hk := g.touch _ i.property hj
      have he := norm_le_pi_norm (g.path B t) ⟨j,hk⟩
      rw [value] at he
      apply (mul_le_mul_of_nonneg_right (g.rate _ i.property _ hj) (norm_nonneg _)).trans
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left he zero_le_two
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (by have : ((g.halo i).card:ℝ) ≤ 8 := by exact_mod_cast g.bound _ i.property
            linarith) (norm_nonneg _)

theorem slope (B : V) (t : ℝ) : ‖g.speed B t‖ ≤ 96*‖g.path B t‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [speed,norm_smul,Real.norm_eq_abs,abs_of_nonneg (g.hw _ i.property),
    norm_flow (H := -g.rest i) (g.outside _ i.property).1.neg,norm_smul,Complex.norm_I,one_mul]
  apply (mul_le_mul_of_nonneg_left (ad_bound ..) (g.hw _ i.property)).trans
  rw [mul_left_comm]
  apply (mul_le_mul_of_nonneg_left (g.near_bound B t i) (by positivity)).trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  linarith only [g.hn _ i.property]

theorem propagate {B : V} {C t : ℝ} (hc : 0 ≤ C)
    (hb : ∀ i ∈ g.E, g.w i * ‖ad (g.term i) B‖ ≤ C) (ht : 0 ≤ t) (i : α) (hi : i ∈ g.E) :
    g.w i * ‖ad (g.term i) (flow g.H B t)‖ ≤ C * Real.exp (96*t) := by
  have h0 : ‖g.path B 0‖ ≤ C := by
    rw [pi_norm_le_iff_of_nonneg hc]
    intro k
    rw [g.value,flow_zero]
    exact hb _ k.property
  have h := norm_le_gronwallBound_of_norm_deriv_right_le
    (show ContinuousOn (g.path B) (Set.Icc 0 t) from
      (continuous_iff_continuousAt.mpr fun s => (g.diff B s).continuousAt).continuousOn)
    (f':=g.speed B) (fun s _ => (g.diff B s).hasDerivWithinAt) h0
    (K:=96) (ε:=0) (fun s _ => by rw [add_zero]; exact g.slope B s) t ⟨ht,le_rfl⟩
  rw [gronwallBound_ε0,sub_zero] at h
  exact (g.value B t ⟨i,hi⟩).symm.le.trans ((norm_le_pi_norm _ _).trans h)

end Net
end Nematic.Velocity
