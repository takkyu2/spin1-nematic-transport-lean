module

public import Nematic.Envelope
public import Nematic.Stationary

/-!
# Forces of invariant words on an arbitrary finite stencil
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Stencil

open Finset


variable {ω : State} {J : ℝ} {F : Finset Cell}

def force (ω : State) (w : Chain Cell) (b : Bool) (x y : Cell) :=
  (read ω ((b,x,y)::w)).re - (read ω (w++[(b,x,y)])).re

theorem lift_chain {w : Chain Cell} (hw : within w (· ∈ F)) :
    ∃ u : Chain (Patch.region F), rename (inPatch (Patch.region F)) u = w ∧
      within u (fun x => x.val ∈ F) := by
  induction w with
  | nil => exact ⟨[],rfl,by simp [within]⟩
  | cons e w ih =>
    rcases e with ⟨b,x,y⟩
    have ⟨hx,hy⟩ := hw _ List.mem_cons_self
    obtain ⟨u,rfl,hu⟩ := ih fun i hi => hw i (List.mem_cons_of_mem _ hi)
    let f : Link (Patch.region F) :=
      (b,⟨x,Patch.sub F hx⟩,⟨y,Patch.sub F hy⟩)
    refine ⟨f::u,rfl,?_⟩
    intro e he
    rcases List.mem_cons.mp he with rfl|he
    · exact ⟨hx,hy⟩
    · exact hu _ he

theorem comm_eq (ht : TI ω) (u : Chain (Patch.region F)) (b : Bool) (x y : Patch.region F) :
    (moment (pull (inPatch (Patch.region F)) ω)
      (edge (b,x,y) * op u - op u * edge (b,x,y))).re =
      force ω (rename (inPatch (Patch.region F)) u) b x.val y.val := by
  unfold force
  have he : edge (b,x,y) = op [(b,x,y)] := by simp [op]
  rw [moment_sub,← op_cons,he,← op_append,local_read ht,local_read ht,Complex.sub_re]
  simp [rename,onSite,inPatch]

theorem term_eq (ht : TI ω) (J : ℝ) (u : Chain (Patch.region F))
    (x y : Patch.region F) (hn : x ≠ y) :
    let m := pull (inPatch (Patch.region F)) ω
    let h := (J:ℂ) • dotSpin x y - (1:ℂ) • dotSpin x y ^ 2
    let w := rename (inPatch (Patch.region F)) u
    (moment m (h * op u - op u * h)).re =
      J * force ω w false x.val y.val - (1+J) * force ω w true x.val y.val := by
  dsimp only
  rw [← comm_eq ht,← comm_eq ht,dot_sq hn,dot_eq]
  simp only [edge,ite_true,Bool.false_eq_true,ite_false,one_smul,
    sub_mul,mul_sub,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,mul_one,one_mul,
    moment_add,moment_sub,moment_smul,Complex.sub_re,Complex.add_re,Complex.re_ofReal_mul]
  ring

def totalForce (ω : State) (F : Finset Cell) (w : Chain Cell) (b : Bool) :=
  ∑ e ∈ Patch.links F, force ω w b e.1 (Patch.tip e)

theorem force_eq (h : Minimizes J 1 ω) (ht : 0 ≤ 1+2*J) (hu : 0 ≤ -J)
    {w : Chain Cell} (hw : within w (· ∈ F)) :
    J * totalForce ω F w false - (1+J) * totalForce ω F w true = 0 := by
  obtain ⟨v,rfl,hv⟩ := lift_chain hw
  have he := Patch.neighborhood F
  have hs := stationary h ht hu he (op v) (quiet v hv)
  let w := rename (inPatch (Patch.region F)) v
  let g := fun x y => J * force ω w false x y - (1+J) * force ω w true x y
  unfold totalForce
  rw [mul_sum,mul_sum,← sum_sub_distrib,← Patch.edge_sum F g]
  simp only [hamiltonian,Complex.ofReal_one,sum_mul,mul_sum,← sum_sub_distrib,
    moment_sum,Complex.re_sum] at hs
  refine Eq.trans (sum_congr rfl fun z hz => ?_) hs
  exact (term_eq h.1 J v z.1 z.2 (he.simple z hz).1).symm

end Nematic.Stencil
