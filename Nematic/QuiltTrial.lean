module

public import Nematic.QuiltPrice

/-!
# A kernel-checkable variational principle for the wider strip
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Quilt

open Strip

namespace Band
variable {D : Type} [Fintype D] {A : Band D}

variable {G : Gate} {U : Channel Leg}

/-- The two real pairing totals in the seam convention. -/
def sum (A : Band D) (G : Gate) (f : Bool) :=
  ∑ j : Phase, ∑ a : Bool, ∑ s : C, ∑ t : C,
    A.price G j a (s,t) (if f then (t,s) else (s,t))

def Enough (A : Band D) (G : Gate) (q x y : ℤ) : Prop :=
  let d := A.weight G
  let t := A.sum G true
  let p := A.sum G false
  48*x*d ≤ q*(3*t+3*p-16*d) ∧ 16*y*d ≤ q*(p-t)

theorem full_total (h : A.Exact) (hg : G.Exact) (hu : G.Lift U) (J : ℝ) :
    h.source.view.total U J 1 =
      8 - J * ((A.sum G true:ℝ) / (A.weight G:ℝ)) +
        (1+J) * ((A.sum G false:ℝ) / (A.weight G:ℝ)) := by
  have he (x y : ℤ) : ((x:ℂ)/y).re = (x:ℝ)/y := by
    simp
  simp only [View.total,View.unitGain,payoff,h.edge hu hg,he,sum,Int.cast_sum,Finset.sum_div,
    ite_true,Bool.false_eq_true,ite_false,Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,Fintype.card_bool,show Fintype.card Phase = 4 from rfl,
    nsmul_eq_mul,Nat.cast_ofNat]
  ring

theorem lower {q x y : ℤ} (h : A.Exact) (hg : G.Exact) (hq : 0 < q) (hc : A.Enough G q x y)
    {J : ℝ} (hj : 0 ≤ 1+2*J) {ω : State} (hm : Minimizes J 1 ω)
    (hs : PointGroup.Symmetric ω) :
    (x:ℝ)/q + (1+2*J)*(y/q) ≤ 5*cBond ω false + 3*(1+2*J)*dBond ω false := by
  obtain ⟨U,hu⟩ := Gate.lift hg
  have hv := h.source.variational U hm
  rw [hs.energy hm.1,full_total h hg hu] at hv
  let d : ℝ := A.weight G
  let t : ℝ := A.sum G true
  let p : ℝ := A.sum G false
  have hd : 0 < d := by
    have h₁ := hg.scale
    have h₂ := h.den_pos
    have he : 0 < A.weight G := by unfold weight; positivity
    unfold d
    exact_mod_cast he
  have hx : 48*x*d ≤ q*(3*t+3*p-16*d) := by unfold d t p; exact_mod_cast hc.1
  have hy : 16*y*d ≤ q*(p-t) := by unfold d t p; exact_mod_cast hc.2
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have he : 8 * (4/3 + ((x:ℝ)/q+(1+2*J)*(y/q))) ≤ 8 - J*(t/d) + (1+J)*(p/d) := by
    field_simp
    linarith only [hx,mul_le_mul_of_nonneg_left hy hj]
  unfold d t p at he
  linarith only [hv,he]

end Band
end Nematic.Quilt
