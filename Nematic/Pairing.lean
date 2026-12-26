module

public import Nematic.FieldKernel

/-!
# Weighted spatial sums of exact local commutators
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Response

open Matrix
open scoped InnerProductSpace

open Function
variable {V W V' W' : Fields} {ω : State}

def pairSum (ω : State) (V W : Fields) (f : Cell → ℝ) :=
  ∑ᶠ z, f z * corr ω V W z

theorem Short.finite {k : ℕ} {c : Cell → ℝ} (hc : Short k c) : HasFiniteSupport c :=
  (cube k).finite_toSet.subset fun z hz => by_contra fun h => hz (hc z h)

theorem Known.support (h : Known V) (g : Known W) (hw : TI ω) :
    HasFiniteSupport (corr ω V W) := by
  obtain ⟨_,hk⟩ := h.short g hw
  exact hk.finite

theorem corr_eq (hw : TI ω) (hv : Known V) (hg : Known W)
    (c : Cell → ℝ) (he : ∀ z, ∀ᶠ D in (atTop : Filter Domain),
      number (rho D ω) (V D z) (W D 0) = c z) :
    corr ω V W = c := by
  funext z
  obtain ⟨D,h1,h2⟩ := ((hv.kernel hg hw z 0).and (he z)).exists
  rw [sub_zero] at h1
  exact h1.symm.trans h2

theorem pair_eq {c : Cell → ℝ} (hc : Kernel ω V W c) (f : Cell → ℝ) :
    pairSum ω V W f = ∑ᶠ z, f z * c z := by
  apply finsum_congr
  intro z
  have he := hc z 0
  rw [sub_zero] at he
  rw [corr,(tendsto_const_nhds.congr' (he.mono fun _ hh => hh.symm)).limUnder_eq]

theorem pair_finset {k : ℕ} {c : Cell → ℝ} (hc : Kernel ω V W c)
    (hs : Short k c) (f : Cell → ℝ) :
    pairSum ω V W f = ∑ z ∈ cube k, f z * c z := by
  rw [pair_eq hc]
  exact finsum_eq_sum_of_support_subset _ fun z hz =>
    by_contra fun h => hz (by simp [hs z h])

theorem pair_congr (ω : State) (f : Cell → ℝ)
    (h : ∀ z, ∀ᶠ D in (atTop : Filter Domain),
      number (rho D ω) (V D z) (W D 0) = number (rho D ω) (V' D z) (W' D 0)) :
    pairSum ω V W f = pairSum ω V' W' f := by
  refine finsum_congr fun z => congrArg (f z * ·) ?_
  exact congrArg lim (Filter.map_congr (h z))

variable {ι : Type} [Fintype ι]

theorem blend_known {T : ι → Fields} (ht : ∀ i, Known (T i)) (u : ι → ℝ) :
    Known (blend u T) :=
  Known.sum (fun i => fun D x => (u i : ℂ) • T i D x) (fun i => (ht i).scale _)

theorem blend_evolved (J : ℝ) (k : ℕ) (u : ι → ℝ) (T : ι → Fields) :
    evolved J k (blend u T) = blend u (fun i => evolved J k (T i)) := by
  funext D x
  simp only [evolved,blend,map_sum,map_smul]

variable {τ : Type} [Fintype τ] {T : ι → Fields} {U : τ → Fields}

theorem pair_blend (hw : TI ω) (ht : ∀ i, Known (T i)) (hu : ∀ j, Known (U j))
    (u : ι → ℝ) (v : τ → ℝ) (f : Cell → ℝ) :
    pairSum ω (blend u T) (blend v U) f =
      ∑ i, ∑ j, u i*v j * pairSum ω (T i) (U j) f := by
  have he : Kernel ω (blend u T) (blend v U)
      (fun z => ∑ i, ∑ j, u i*v j*corr ω (T i) (U j) z) := by
    intro x y
    filter_upwards [eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (ht i).kernel (hu j) hw x y] with D hd
    simp only [blend,number_linear,hd]
  have hs (i j) : HasFiniteSupport (fun z => f z * (u i * v j * corr ω (T i) (U j) z)) :=
    (((ht i).support (hu j) hw).mul_right (fun _ => u i*v j)).mul_right f
  rw [pair_eq he]
  simp only [Finset.mul_sum]
  rw [finsum_sum_comm _ _ (fun i _ => HasFiniteSupport.sum (fun j => hs i j) _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [finsum_sum_comm _ _ (fun j _ => hs i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pairSum,mul_finsum]
  exact finsum_congr fun _ => by ring

end Nematic.Response
