module

public import Nematic.WeightedCut
public import Nematic.Bragg

/-!
# Extremal weights and the strict duplication argument
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.RP

open Matrix
open scoped ComplexOrder MatrixOrder


open Mirror

variable {L : ℕ} {t u p δ : ℝ}

def fee (t u p δ : ℝ) (ψ : Wave (Site L)) (f : Site L → ℝ) :=
  ∑ b, ∑ x, charge t u p δ ψ f x (x + project L (step b))

theorem sum_loss (h : Even (L+3)) (a : Bool) (z : Site L)
    (t u p δ : ℝ) (ψ : Wave (Site L)) (f : Site L → ℝ) :
    let ℓ := lossAt h a z t u p δ ψ f
    let d := line h a z
    (∑ b, ∑ x, (ℓ x (x+project L (step b)) +
       ℓ (flip a z x) (flip a z (x+project L (step b))))) =
      2 * (fee t u p δ (d.first ψ) (dupL a z f) + fee t u p δ (d.second ψ) (dupR a z f)
        - 2 * fee t u p δ ψ f) := by
  simp only [Finset.sum_add_distrib,fun b => sum_ref a b z _ (loss_symm h a z t u p δ ψ f)]
  simp only [Finset.sum_add_distrib,lossAt,Finset.sum_sub_distrib,← Finset.mul_sum,fee]
  ring

theorem match_neighbour (h : Even (L+3)) (a : Bool) (x : Site L)
    (ht : 0 ≤ t) (hu : 0 ≤ u) (p : ℝ) (hd : 0 < δ) (ψ : Wave (Site L)) (f : Site L → ℝ)
    (he : let z := x+project L (step a)
          let d := line h a z
          2*fee t u p δ ψ f ≤ fee t u p δ (d.first ψ) (dupL a z f) +
            fee t u p δ (d.second ψ) (dupR a z f)) :
    f (x+project L (step a)) = f x := by
  let z := x+project L (step a)
  let ℓ := lossAt h a z t u p δ ψ f
  let D (b : Bool) (y : Site L) := ℓ y (y+project L (step b)) +
       ℓ (flip a z y) (flip a z (y+project L (step b)))
  have hg (b y) : D b y ≤ 0 := all_bonds h a z ht hu p hd ψ f b y
  have hs : ∑ b, ∑ y, D b y = 0 := by
    apply le_antisymm (Finset.sum_nonpos fun b _ => Finset.sum_nonpos fun y _ => hg b y)
    unfold D ℓ
    rw [sum_loss h a z t u p δ ψ f]
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr he)
  have hh := (Finset.sum_eq_zero_iff_of_nonpos fun b _ =>
    Finset.sum_nonpos fun y _ => hg b y).mp hs a (Finset.mem_univ _)
  have hk := (Finset.sum_eq_zero_iff_of_nonpos fun y _ => hg a y).mp hh x (Finset.mem_univ _)
  have hy : flip a z x = z := start_cross a x
  have hx : flip a z z = x := by
    conv_lhs => rhs; rw [← hy]
    exact flip_sq _ _ _
  have hw := across_bound h a z ht hu p δ ψ f x
  change lossAt h a z t u p δ ψ f x z + lossAt h a z t u p δ ψ f (flip a z x) (flip a z z) = 0 at hk
  rw [hy,hx,loss_symm _ _ _ _ _ _ _ _ _ z x] at hk
  rw [hy] at hw
  by_contra hn
  have hh' := mul_pos hd (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hn)))
  change 0 < δ*(f x - f z)^2 at hh'
  linarith only [hk,hw,hh']

theorem constant_fee (h : Even (L+3)) (ht : 0 ≤ t) (hu : 0 ≤ u) (p : ℝ) (hd : 0 < δ)
    (ψ : Wave (Site L)) (hψ : mass ψ = 1) (f : Site L → ℝ) :
    ∃ (φ : Wave (Site L)) (c : ℝ), mass φ = 1 ∧ fee t u p δ φ (fun _ => c) ≤ fee t u p δ ψ f := by
  let D := Set.univ.pi (fun _ : Site L => Set.range f)
  have hc : IsCompact D := isCompact_univ_pi fun _ => (Set.finite_range f).isCompact
  have hf : f ∈ D := fun _ _ => Set.mem_range_self _
  have hh : Continuous (fun q : Wave (Site L) × (Site L → ℝ) => fee t u p δ q.1 q.2) := by
    have hv := @continuous_ev (Site L) inferInstance
    unfold fee charge bare sqPair prodMean
    fun_prop
  obtain ⟨⟨φ,g⟩,⟨hφ,hg⟩,hmin⟩ := ((unit_compact (Site L)).prod hc).exists_isMinOn
    ⟨(ψ,f),hψ,hf⟩ hh.continuousOn
  have he (a : Bool) (x : Site L) : g (x+project L (step a)) = g x := by
    let z := x+project L (step a)
    let d := line h a z
    have h1 : dupL a z g ∈ D := by intro i _; unfold dupL; split <;> exact hg _ trivial
    have h2 : dupR a z g ∈ D := by intro i _; unfold dupR; split <;> exact hg _ trivial
    refine match_neighbour h a x ht hu p hd φ g ?_
    rw [two_mul]
    exact add_le_add (hmin (a:=(d.first φ,dupL a z g)) ⟨(d.first_mass _).trans hφ,h1⟩)
      (hmin (a:=(d.second φ,dupR a z g)) ⟨(d.second_mass _).trans hφ,h2⟩)
  have hg' : g = fun _ => g 0 := by
    funext i
    have hi := constant_of_steps (fun y => g (project L y))
      (fun a y => by simp only [project_add,he]) (liftSite L i)
    change g i = g (0,0)
    simpa [project,liftSite] using hi
  refine ⟨φ,g 0,hφ,?_⟩
  have hw : fee t u p δ φ g ≤ fee t u p δ ψ f := hmin (a:=(ψ,f)) ⟨hψ,hf⟩
  exact (congrArg (fee t u p δ φ) hg').symm.le.trans hw

end Nematic.RP
