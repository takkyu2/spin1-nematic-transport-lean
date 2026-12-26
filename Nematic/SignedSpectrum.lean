module

public import Nematic.Green

/-!
# Fourier moments for signed, not necessarily even, local correlations
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Spectral

open Finset

abbrev Cov := Cell → ℝ

/-- Only the even part of a real cross correlation is paired with our tests. -/
structure Models (w : Cov) (S : Functional) : Prop where
  cont : Continuous S
  cos : ∀ x, S (cs x) = (w (-x) + w x)/2

variable {w u : Cov} {S T : Functional}

theorem models_pos (h : PositiveKernel w) : ∃ S, Models w S := by
  obtain ⟨S,hs⟩ := fejer_cluster h
  refine ⟨S,hs.inc.continuous,fun x => ?_⟩
  apply hs.value
  simp only [fejer_coeff]
  simpa only [one_mul] using (((overlap_limit (-x)).mul_const (w (-x))).add
    ((overlap_limit x).mul_const (w x))).div_const 2

theorem Models.sub (h : Models w S) (h' : Models u T) : Models (w-u) (S-T) where
  cont := h.cont.sub h'.cont
  cos x := by rw [LinearMap.sub_apply,h.cos,h'.cos,Pi.sub_apply,Pi.sub_apply]; ring

theorem Models.scale (h : Models w S) (a : ℝ) : Models (a • w) (a • S) where
  cont := h.cont.const_smul a
  cos x := by
    simp only [LinearMap.smul_apply,h.cos,Pi.smul_apply,smul_eq_mul]
    ring

theorem Models.mass (h : Models w S) : S 1 = w 0 := by
  rw [← cs_zero,h.cos,neg_zero]
  ring

theorem Models.trig {P : Symbol} (h : Models w S) (hp : Trig P) :
    Tendsto (fun L => uniform (fejer L w * P)) atTop (𝓝 (S P)) := by
  induction hp with
  | wave x =>
    rw [h.cos]
    change Tendsto (fun L => weighted uniform (fejer L w) (cs x)) _ _
    simp only [fejer_coeff]
    simpa only [one_mul] using (((overlap_limit (-x)).mul_const (w (-x))).add
      ((overlap_limit x).mul_const (w x))).div_const 2
  | add _ _ ha hb => simpa only [mul_add,map_add] using ha.add hb
  | scale a _ ht => simpa only [mul_smul_comm,map_smul,smul_eq_mul] using ht.const_mul a

def drift (w : Cov) : Cov := fun x => lap w x / 4
def edgeWeight : Symbol := 1 - gamma

theorem edge_nn (k : Zone) : 0 ≤ edgeWeight k := sub_nonneg.mpr (abs_le.mp (g_bound k)).2

theorem Models.drift (h : Models w S) :
    Models (Spectral.drift w) (weighted S edgeWeight) := by
  refine ⟨h.cont.comp (continuous_const.mul continuous_id),fun x => ?_⟩
  change S ((1-gamma) * cs x) = _
  simp only [Spectral.drift,lap,gamma,Fintype.sum_bool,sub_mul,one_mul,smul_mul_assoc,add_mul,
    mul_comm (cs _) (cs x),cs_mul,map_add,map_sub,map_smul,smul_eq_mul,h.cos]
  simp only [sub_eq_add_neg,neg_add_rev,neg_neg,add_comm]
  ring

theorem Models.polar {v r : Cov} (hp : PositiveKernel v) (hm : PositiveKernel r)
    (h : ∀ z, v (-z) + v z - (r (-z)+r z) = 4*(w (-z)+w z)) :
    ∃ S, Models w S := by
  obtain ⟨P,hP⟩ := models_pos hp
  obtain ⟨M,hM⟩ := models_pos hm
  refine ⟨(1/4:ℝ) • (P-M),⟨(hP.cont.sub hM.cont).const_smul _,fun z => ?_⟩⟩
  rw [LinearMap.smul_apply,smul_eq_mul,LinearMap.sub_apply,hP.cos,hM.cos]
  linarith only [h z]

end Nematic.Spectral
