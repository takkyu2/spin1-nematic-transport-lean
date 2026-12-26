module

public import Nematic.Diamagnetic
public import Nematic.ShiftResponse

/-!
# Zero-momentum Kubo formula including the diamagnetic contact
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Response

open Matrix
open scoped InnerProductSpace

open SpinKubo

variable {J : ℝ} {ω : State} {V : Fields}

def raw (s : Sections J ω) (V : Fields) (t : ℕ × Domain) :=
  moments (uniformWeights s V t) (squares (s t.2).E)

theorem uniform_moment (hw : TI ω) (s : Sections J ω) (hv : Known V)
    (ha : ∀ D, ∀ x ∈ D, (V D x)ᴴ = V D x) (L j : ℕ) :
    ∀ᶠ D in (atTop : Filter Domain), raw s V (L,D) j =
      average L 0 0 (corr ω V (evolved J (2*j+1) V)) := by
  have hm (i : ℕ) := (hv.evolve J i).core.probe_mem (square L) (fun _ => 1)
  have hc := hv.kernel (hv.evolve J (2*j+1)) hw
  filter_upwards [eventually_ge_atTop (square L),
    (eventually_all_finset (Finset.range (2*j+1))).mpr fun i _ => hm i,
    hc.sum (square L) (fun _ => 1) (fun _ => 1)] with D hd hg he
  have hF : (uniformTest V L D)ᴴ = uniformTest V L D := by
    simp only [uniformTest,probe,Complex.ofReal_one,one_smul,conjTranspose_sum]
    exact Finset.sum_congr rfl fun x hx => ha D x (hd hx)
  have hF' : ∀ i < 2*j+1, (delta (energy D J) ^ i) (uniformTest V L D) ∈ interior (core D) := by
    intro i hi
    rw [uniformTest,probe_evolved]
    exact hg i (Finset.mem_range.mpr hi)
  have hh := (s D).good.oscillator (hw.1.rep _) (energy_adj D J) hF j hF'
  rw [uniformTest,probe_evolved,he] at hh
  have h1 : wave 0 0 = fun _ => 1 := by funext z; simp [wave]
  have h0 : sine 0 0 = fun _ => 0 := by funext z; simp [sine]
  rw [average,h1,h0,← hh]
  simp only [raw,moments,uniformWeights,uniformTest,kernelForm,zero_mul,Finset.sum_const_zero,
    add_zero,Finset.mul_sum,mul_assoc]

theorem uniform_limit (hw : TI ω) (s : Sections J ω) (hv : Known V)
    (ha : ∀ D, ∀ x ∈ D, (V D x)ᴴ = V D x) (j : ℕ) :
    Tendsto (fun t => raw s V t j) growing
      (𝓝 (pairSum ω V (evolved J (2*j+1) V) (fun _ => 1))) := by
  have hc := hv.kernel (hv.evolve J (2*j+1)) hw
  obtain ⟨k,hk⟩ := hv.short (hv.evolve J (2*j+1)) hw
  have he : (fun _ : Cell => (1:ℝ)) = wave 0 0 := by funext z; simp [wave]
  rw [he,pair_finset hc hk]
  have ht : Tendsto Prod.fst growing (atTop : Filter ℕ) := fun _ hu =>
    eventually_curry_iff.mpr (Eventually.mono hu fun _ h => Eventually.of_forall fun _ => h)
  exact ((average_tendsto hk 0 0).comp ht).congr'
    (eventually_curry_iff.mpr (Eventually.of_forall fun L =>
      (uniform_moment hw s hv ha L j).mono fun _ he => he.symm))

theorem current_limit (hm : Minimizes J 1 ω) (ht : 0 ≤ 1+2*J) (hu : 0 ≤ -J)
    (s : Sections J ω) (a : C → ℝ) (e : Spatial) {ν : ℝ} (hν : 0 < ν) :
    Tendsto (kubo s a e ν) growing (𝓝 (optical s a e ν)) := by
  let V := current J (generator a) e
  have hg (j : ℕ) : Tendsto (fun t => raw s V t j) growing (𝓝 (optic J ω a e (j+1))) := by
    rw [← optical_shift hm ht hu]
    exact uniform_limit hm.1 s (current_known _ _ _) (fun D _ hx => current_adj J (generator_adj a) e D hx) j
  let f := fun t => transform (uniformWeights s V t) (squares (s t.2).E)
  have hs (t) : Fits (raw s V t) (f t) := by
    refine fits_discrete (fun i => ?_) (fun i => sq_nonneg _)
    have := (s t.2).good.nonneg i
    have := volume_pos t.1
    unfold uniformWeights weight
    positivity
  have hl := tendsto_of_moments (Eventually.of_forall hs) hg
    (shifted_growth (optic_growth ht hu hm.1 a e)) (shifted_optical ht hu hm.1 s a e) hν
  have hh := (hl.div_const (ν^2)).const_sub (diamagnetic J ω (generator a) e)
  rw [optical_contact hm.1 ht hu,mul_div_cancel_left₀ _ (by positivity),sub_sub_cancel] at hh
  apply hh.congr
  intro t
  simp only [f,transform,line,kubo,V,squares,Finset.sum_div]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by field_simp

end Nematic.Response
