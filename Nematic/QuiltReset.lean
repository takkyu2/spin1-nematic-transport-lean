module

public import Nematic.QuiltTrack
public import Nematic.Reset

/-!
# Reversible integral strip tensor with an exactly stationary completion
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Quilt

open Strip

variable {D : Type} [Fintype D]

structure Band (D : Type) where
  T : D → Column → D → ℤ
  r : D → ℤ
  R : D → D → ℤ
  N : ℤ

namespace Band

variable (A : Band D)

def mass := ∑ a, A.r a * A.r a
def spare := ∑ a, A.r a * A.R a a

def split (a : D) (s : Column) (b c : D) (t : Column) (d : D) : ℝ :=
  (A.T a s b:ℝ) * A.T c t d +
    if s=0 ∧ t=0 then (A.R a c:ℝ) * A.R b d / A.spare else 0

def amp (a : D) := Real.sqrt (A.r a)
def gauge (a c : D) := A.amp a * A.amp c

def output : Flow D := fun a s b c t d =>
  A.split a s b c t d * A.gauge b d / (A.gauge a c * A.N)

def boundary (b d : D) (s t : Column) : ℤ :=
  (∑ a, A.r a * (A.T a s b * A.T a t d)) +
    if s=0 ∧ t=0 then A.R b d else 0

structure Exact (A : Band D) : Prop where
  total : 0 < A.mass
  scale : 0 < A.N
  reset : 0 < A.spare
  weight : ∀ a, 0 < A.r a
  pos : Admissible A.R
  symm : ∀ a s b, A.T a s b = A.T b s a
  fixed : ∀ b d, ∑ s, A.boundary b d s s = if b=d then A.r b * A.N else 0

namespace Exact
variable {A} (h : A.Exact)
include h

theorem den : 0 < (A.N:ℝ) := by exact_mod_cast h.scale
theorem full : 0 < (A.mass:ℝ) := by exact_mod_cast h.total
theorem extra : 0 < (A.spare:ℝ) := by exact_mod_cast h.reset
theorem weight_pos (a : D) : 0 < (A.r a:ℝ) := by exact_mod_cast h.weight a

theorem nonzero (a : D) : 0 < A.amp a := Real.sqrt_pos.mpr (h.weight_pos a)

theorem diag (a : D) : A.gauge a a = A.r a :=
  Real.mul_self_sqrt (h.weight_pos a).le

theorem size (a b : D) : 0 < A.gauge a b := mul_pos (h.nonzero a) (h.nonzero b)

theorem parts : Kraus A.split := by
  obtain ⟨f,hf⟩ := h.pos.gram
  let B := fun (u : Unit ⊕ (D × D)) (a : D) (s : Column) (b : D) =>
    Sum.elim (fun _ => (A.T a s b:ℝ))
      (fun p : D × D => if s=0 then f a p.1 * f b p.2 / Real.sqrt A.spare else 0) u
  refine ⟨_,inferInstance,B,fun a s b c t d => ?_⟩
  rw [split,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [B,Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique]
  by_cases hs : s=0
  · by_cases ht : t=0
    · simp only [hs,ht,ite_true,true_and,div_mul_div_comm,← sq,Real.sq_sqrt h.extra.le,
        mul_mul_mul_comm (f a _) (f b _) (f c _) (f d _),← Finset.sum_div,
        ← Finset.mul_sum,← Finset.sum_mul,← hf]
    · simp [ht]
  · simp [hs]

theorem physical : Kraus A.output := by
  obtain ⟨ι,_,v,hv⟩ := h.parts
  refine ⟨ι,inferInstance,fun i a s b =>
    v i a s b * A.amp b / (A.amp a * Real.sqrt A.N),fun a s b c t d => ?_⟩
  simp only [output,hv,gauge,Finset.sum_mul,Finset.sum_div,div_mul_div_comm,
    mul_mul_mul_comm _ (A.amp b) _ (A.amp d),
    mul_mul_mul_comm _ (Real.sqrt _) _ (Real.sqrt _),Real.mul_self_sqrt h.den.le]

theorem contraction (b d : D) (s t : Column) :
    (∑ a, (A.r a:ℝ) * A.split a s b a t d) = (A.boundary b d s t:ℝ) := by
  have he : (∑ a, (A.r a:ℝ) * A.R a a) = A.spare := by simp [spare]
  have hh : ∑ a, (A.r a:ℝ) * ((A.R a a:ℝ) * A.R b d / A.spare) = A.R b d := by
    simp_rw [← mul_div_assoc,← mul_assoc,← Finset.sum_div,← Finset.sum_mul,he]
    exact mul_div_cancel_left₀ _ h.extra.ne'
  simp only [split,boundary,mul_add,Finset.sum_add_distrib,
    Int.cast_add,Int.cast_sum,Int.cast_mul,apply_ite ((↑) : ℤ → ℝ),Int.cast_zero]
  by_cases H : s=0 ∧ t=0 <;> simp only [H,true_and,ite_true,ite_false,hh,mul_zero,Finset.sum_const_zero]

theorem flip (a b c d : D) (s t : Column) :
    A.split a s b c t d = A.split b s a d t c := by
  rw [split,split,h.symm a s b,h.symm c t d,mul_comm (A.R a c:ℝ)]


theorem back (a c : D) (s t : Column) :
    ∑ b, A.output a s b c t b = (A.boundary a c s t:ℝ)/(A.gauge a c * A.N) := by
  rw [← h.contraction]
  simp only [output,Finset.sum_div,h.diag]
  exact Finset.sum_congr rfl fun b _ => by rw [h.flip,mul_comm]

theorem front (b d : D) (s t : Column) :
    (∑ a, ((A.r a:ℝ) * A.r a / A.mass) * A.output a s b a t d) =
      (A.boundary b d s t:ℝ) * A.gauge b d / (A.mass*A.N:ℝ) := by
  rw [← h.contraction,Finset.sum_mul,Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [output,h.diag]
  have := h.weight_pos a
  field_simp

theorem cap (b d : D) :
    (∑ s, (A.boundary b d s s:ℝ)) = if b=d then (A.r b:ℝ) * A.N else 0 := by
  simp only [← Int.cast_sum,h.fixed,apply_ite ((↑) : ℤ → ℝ),Int.cast_mul,Int.cast_zero]

theorem preserve (a c : D) :
    ∑ b, ∑ s, A.output a s b c s b = if a=c then 1 else 0 := by
  rw [Finset.sum_comm]
  simp_rw [h.back]
  rw [← Finset.sum_div,h.cap]
  split
  · subst c
    rw [h.diag,div_self (mul_pos (h.weight_pos a) h.den).ne']
  · simp

theorem stable (b d : D) :
    ∑ a, ((A.r a:ℝ)*A.r a/A.mass) * ∑ s, A.output a s b a s d =
      if b=d then (A.r b:ℝ) * A.r b / A.mass else 0 := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [h.front]
  rw [← Finset.sum_div,← Finset.sum_mul,h.cap]
  split
  · subst d
    rw [h.diag]
    field_simp [h.den.ne']
  · simp

def source (h : A.Exact) : Source D where
  p a := (A.r a:ℝ) * A.r a / A.mass
  nonnegative a := div_nonneg (mul_self_nonneg _) h.full.le
  norm := by
    rw [← Finset.sum_div,div_eq_iff h.full.ne']
    simp [mass]
  K := A.output
  kraus := h.physical
  trace := h.preserve
  fixed := h.stable

end Exact
end Band
end Nematic.Quilt
