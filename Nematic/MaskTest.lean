module

public import Nematic.MaskWaves

/-!
# Combining several pairs of masks before using the infrared inequality
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Mask

open Finset Spectral

abbrev Fans := List (Wave × Wave)

def collect (f g : Wave × Wave → Wave) (a : Fans) : Wave :=
  a.flatMap fun z => cross (f z) (g z)

structure Test where
  source : Wave
  probe : Wave
  overlap : Wave

def channels (a : Fans) : Test :=
  ⟨collect Prod.fst Prod.fst a,collect Prod.snd Prod.snd a,collect Prod.fst Prod.snd a⟩

structure Admissible (u : Test) : Prop where
  source : ∀ k, 0 ≤ field cs u.source k
  probe : ∀ k, 0 ≤ field cs u.probe k
  holds : ∀ k m, 0 ≤ m → Real.sqrt (3/4*m) * (16 * field cs u.overlap k) ≤
     field cs u.source k + 48 * m * field cs u.probe k

theorem admitted (a : Fans) : Admissible (channels a) := by
  induction a with
  | nil => constructor <;> simp [channels,collect]
  | cons z a ih =>
    obtain ⟨hx,hy,h⟩ := ih
    constructor
    · intro k
      exact (add_nonneg (cross_nn z.1 k) (hx k)).trans_eq
        (by simp [channels,collect])
    · intro k
      exact (add_nonneg (cross_nn z.2 k) (hy k)).trans_eq
        (by simp [channels,collect])
    · intro k m hm
      have he := add_le_add (cross_bound z.1 z.2 k hm) (h k m hm)
      simp only [channels,collect,List.flatMap_cons,field_append,ContinuousMap.add_apply] at he ⊢
      linarith only [he]

theorem Admissible.change {u v : Test} (h : Admissible u)
    (hs : field cs u.source = field cs v.source) (hp : field cs u.probe = field cs v.probe)
    (ho : field cs u.overlap = field cs v.overlap) : Admissible v := by
  constructor
  · rw [← hs]; exact h.source
  · rw [← hp]; exact h.probe
  · rw [← hs,← hp,← ho]; exact h.holds

def bill (u w : ℝ) (p : Test) :=
  field cs p.source + (48:ℝ) • (massAt u w * field cs p.probe)

variable {J : ℝ} {ω : State} {p : Test}

theorem allowance (h : Minimizes J 1 ω) (ht : 0 ≤ 1+2*J) (hu : 0 ≤ -J)
    (hs : PointGroup.Symmetric ω) (hp : Admissible p) (hm : 0 ≤ mass p.overlap) :
    16 * eval (qCorr ω 0) p.overlap ≤
      green (bill (lowCoeff J 1 ω false) (highCoeff J 1 ω false) p)
      + (16 * (mass p.overlap : ℝ)) * (bragg ω/20) := by
  obtain ⟨S,hS⟩ := static_spectrum h.1
  obtain ⟨hl,hr⟩ := coeff_pos h ht hu (hs.low J 1) (hs.high J 1)
  have hv : S ((16:ℝ) • field cs p.overlap) = 16 * eval (qCorr ω 0) p.overlap := by
    simp only [map_smul,field_map,hS.coeff,smul_eq_mul]
  rw [← hv]
  refine signed_filter h ht hu hs hS (Trig.scale 16 (field_trig _)) (by simp [field_one])
    (by positivity) ?_ ?_
  · intro k
    exact add_nonneg (hp.source k) (mul_nonneg (by norm_num : (0:ℝ) ≤ 48)
      (mul_nonneg (massAt_nn hl hr k) (hp.probe k)))
  · intro k
    simpa only [bill,ContinuousMap.add_apply,ContinuousMap.smul_apply,ContinuousMap.mul_apply,
      smul_eq_mul,mul_assoc] using hp.holds k _ (massAt_nn hl hr k)

end Nematic.Mask
