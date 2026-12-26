module

public import Nematic.WeightedTotal

/-!
# Weighted torus pressure from the microscopic Hamiltonian
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.RP

open Matrix
open scoped ComplexOrder MatrixOrder


open Mirror

variable {L : ℕ} {u : ℝ}

def reduced (u : ℝ) (L : ℕ) := boxPressure (-u) 1 L - 2

def yieldAt {X : Type} (u : ℝ) (m : Table X) (x y : X) :=
  gain (-u) 1 m x y - (m []).re

theorem fee_nonneg (h : Even (L+3)) (ht : 0 ≤ 1-2*u) (hu : 0 ≤ u) {δ : ℝ} (hd : 0 < δ)
    (ψ : Wave (Site L)) (hm : mass ψ = 1) (f : Site L → ℝ) :
    0 ≤ fee (1-2*u) u (reduced u L) δ ψ f := by
  obtain ⟨φ,c,hφ,he⟩ := constant_fee h ht hu (reduced u L) hd ψ hm f
  obtain ⟨g,_,hg⟩ := exists_ground (-u) 1 (torus L).edges
  have hh := hg.2 _ (pure_ensemble hφ)
  rw [bare_total _ _ _ hφ,← box_value hg,neg_neg,mul_neg,← sub_eq_add_neg] at hh
  refine le_trans ?_ he
  have hp : 0 ≤ total (bare (1-2*u) u) φ + reduced u L * volume L := by
    unfold reduced
    linarith only [hh]
  apply (mul_nonneg (sq_nonneg c) hp).trans_eq
  simp only [fee,charge,sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    mul_zero,add_zero,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,Fintype.card_bool,Nat.cast_ofNat,total,volume]
  ring

theorem weighted_price (h : Even (L+3)) (ht : 0 ≤ 1-2*u) (hu : 0 ≤ u)
    (ψ : Wave (Site L)) (hm : mass ψ = 1) (f : Site L → ℝ) :
    (∑ b, ∑ x, f x * f (x+project L (step b)) *
      yieldAt u (pureMoments ψ) x (x+project L (step b))) ≤ reduced u L * ∑ x, f x^2 := by
  have hc : Continuous (fun δ : ℝ => fee (1-2*u) u (reduced u L) δ ψ f) := by
    unfold fee charge
    fun_prop
  have hh := ge_of_tendsto (hc.continuousWithinAt (x:=0) (s:=Set.Ioi 0)).tendsto
    (show ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 ≤ fee (1-2*u) u (reduced u L) δ ψ f from
      eventually_mem_nhdsWithin.mono fun _ hδ => fee_nonneg h ht hu hδ ψ hm f)
  have he (x y) : yieldAt u (pureMoments ψ) x y = -bare (1-2*u) u ψ x y := by
    rw [yieldAt,bare_gain _ _ _ hm,ensemble_empty (pure_ensemble hm),Complex.one_re,
      neg_neg,mul_neg,← sub_eq_add_neg]
    ring
  have hf (b) : ∑ x, f (x+project L (step b))^2 = ∑ x, f x^2 :=
    Equiv.sum_comp (Equiv.addRight _) (fun x => f x^2)
  simp only [fee,charge,zero_mul,add_zero,Finset.sum_add_distrib,← Finset.mul_sum,hf,
    Finset.sum_const,Finset.card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat] at hh
  simp only [he,mul_neg,Finset.sum_neg_distrib]
  linarith only [hh]

end Nematic.RP
