module

public import Nematic.QuiltReset
public import Nematic.QuiltView

/-!
# Contractions of a reflection-symmetric auxiliary transfer
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Quilt

open Strip

namespace Band
variable {D : Type} [Fintype D] {A : Band D}

def contract (A : Band D) (v : Word Leg) (b d : D) : ℂ :=
  ∑ s, ∑ t, (A.boundary b d s t:ℂ) * wordOp v s t

namespace Exact
variable (h : A.Exact)

theorem enter (v : Word Leg) (b d : D) :
    propagate A.output v h.source.start b d =
      A.contract v b d * A.gauge b d / (A.mass*A.N:ℂ) := by
  simp only [propagate,Source.start,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  simp only [flow,Finset.mul_sum,contract,Finset.sum_mul,Finset.sum_div]
  simp_rw [Finset.sum_comm (s:=(Finset.univ : Finset D)) (t:=(Finset.univ : Finset Column))]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  simp only [source,← mul_assoc,← Finset.sum_mul,← Complex.ofReal_mul,← Complex.ofReal_sum,h.front]
  simp only [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_intCast]
  ring

include h in
theorem leave (v : Word Leg) (a c : D) :
    ∑ b, flow A.output v b b a c = A.contract v a c / (A.gauge a c * A.N:ℂ) := by
  simp only [flow,contract,Finset.sum_div]
  simp_rw [Finset.sum_comm (s:=(Finset.univ : Finset D)) (t:=(Finset.univ : Finset Column))]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  simp only [← Finset.sum_mul,← Complex.ofReal_sum,h.back,Complex.ofReal_div,Complex.ofReal_intCast,
    Complex.ofReal_mul]
  ring

theorem oneColumn (v : Word Leg) :
    h.source.single v = (∑ b, A.contract v b b * A.r b) / (A.mass*A.N:ℂ) := by
  rw [Source.single,show h.source.K=A.output from rfl]
  simp only [h.enter,h.diag,Complex.ofReal_intCast,Finset.sum_div]

theorem twoColumns (u v : Word Leg) :
    h.source.double u v =
      (∑ a, ∑ c, A.contract u a c * A.contract v a c) / (A.mass*A.N*A.N:ℂ) := by
  rw [Source.double,show h.source.K=A.output from rfl]
  unfold propagate
  rw [Finset.sum_comm]
  refine Eq.trans (b:=∑ a, ∑ c, (A.contract u a c * A.contract v a c) /
    (A.mass*A.N*A.N:ℂ)) ?_ (by simp only [Finset.sum_div])
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.mul_sum,h.leave]
  change propagate A.output u h.source.start a c * _ = _
  rw [h.enter]
  have hg : (A.gauge a c:ℂ) ≠ 0 := by exact_mod_cast (h.size a c).ne'
  field_simp

end Exact

def side (lower : Bool) (s w : Half) : Column :=
  if lower then Strip.join w s else Strip.join s w

def arm (A : Band D) (lower : Bool) (x : Slot) (b d : D) : ℤ :=
  ∑ w : Half, A.boundary b d (side lower x.1 w) (side lower x.2 w)

def edgeWord (lower : Bool) (x : Slot) := if lower then upstream x else downstream x

theorem contract_unit (x y : Slot) (b d : D) :
    A.contract (unit x y) b d = (A.boundary b d (Strip.join x.1 y.1)
      (Strip.join x.2 y.2) : ℂ) := by
  simp only [contract,sum_sides,unit_at]
  rcases x with ⟨_,_⟩
  rcases y with ⟨_,_⟩
  simp [ite_and,mul_ite]

theorem edge_at_low (x : Slot) (a b c d : Half) :
    wordOp (upstream x) (Strip.join a b) (Strip.join c d) =
      (if a=c then 1 else 0) * (if b=x.1 ∧ d=x.2 then 1 else 0) := by
  rw [show upstream x = pairWord ([] : Word Bool) (bit x) from rfl,word_factor,wordOp_nil,
    Matrix.one_apply,bit,unit_entry]

theorem edge_at_high (x : Slot) (a b c d : Half) :
    wordOp (downstream x) (Strip.join a b) (Strip.join c d) =
      (if a=x.1 ∧ c=x.2 then 1 else 0) * (if b=d then 1 else 0) := by
  rw [show downstream x = pairWord (bit x) ([] : Word Bool) by simp [downstream,pairWord],
    word_factor,wordOp_nil,Matrix.one_apply,bit,unit_entry]

theorem contract_edge (j : Bool) (x : Slot) (b d : D) :
    A.contract (edgeWord j x) b d = (A.arm j x b d:ℂ) := by
  cases j <;> simp [contract,edgeWord,sum_sides,edge_at_low,edge_at_high,arm,side,
    ite_and,mul_ite]

def den (A : Band D) := A.mass * A.N * A.N

def center (A : Band D) (x y : Slot) :=
  (∑ b, A.boundary b b (Strip.join x.1 y.1) (Strip.join x.2 y.2) * A.r b) * A.N

def endpt (A : Band D) (j : Bool) (x : Slot) :=
  (∑ b, A.arm j x b b * A.r b) * A.N

def run (A : Band D) (j : Bool) (x y : Slot) :=
  ∑ a, ∑ c, A.arm j x a c * A.arm j y a c

namespace Exact

variable (h : A.Exact)

include h in
theorem den_pos : 0 < A.den := mul_pos (mul_pos h.total h.scale) h.scale

theorem inside (x y : Slot) :
    h.source.single (unit x y) = (A.center x y : ℂ) / A.den := by
  simp only [h.oneColumn,contract_unit,Band.den,center,Int.cast_mul,Int.cast_sum]
  have := h.scale
  rw [mul_div_mul_right _ _ (by exact_mod_cast this.ne' : (A.N:ℂ) ≠ 0)]

theorem edge1 (j : Bool) (x : Slot) :
    h.source.single (edgeWord j x) = (A.endpt j x : ℂ) / A.den := by
  simp only [h.oneColumn,contract_edge,Band.den,endpt,Int.cast_mul,Int.cast_sum]
  rw [mul_div_mul_right _ _ (by exact_mod_cast h.scale.ne' : (A.N:ℂ) ≠ 0)]

theorem edge2 (j : Bool) (x y : Slot) :
    h.source.double (edgeWord j x) (edgeWord j y) = (A.run j x y : ℂ) / A.den := by
  simp only [h.twoColumns,contract_edge,Band.den,run,Int.cast_mul,Int.cast_sum]

end Exact
end Band
end Nematic.Quilt
