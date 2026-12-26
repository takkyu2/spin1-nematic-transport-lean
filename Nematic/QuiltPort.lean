module

public import Nematic.QuiltPanels

/-!
# Four-spin seam verification by sparse row selection
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Quilt

open Strip

open Crate Crate.Shape


structure Seam where
  V : Pack (Column × Column)
  R : Pack (Column × Column)
  N : ℤ

namespace Seam

variable (S : Seam)

def gate : Gate where
  V a b := S.V.get (b,a)
  R a c := S.R.get (a,c)
  N := S.N

def choose (p : Mark) (u : Column) : ℕ :=
  match p u with
  | none => Radix.bias S.V.width S.V.width (Shape.size Column)
  | some v => (S.V.column v).data

def pick (p : Mark) : Pack (Column × Column) :=
  Pack.tab S.V.width (fun i => S.choose p (atIndex i))

def raw (p : Mark) : Pack (Column × Column) :=
  (S.V.mm (S.pick p)).plus (if p 0 = some 0 then S.R else Pack.zeros _)

def slot (p : Mark) : Pack (Slot × Slot) :=
  let a := S.raw p
  Pack.foldLegs (⟨a.width,a.data⟩ : Pack ((Half × Half) × (Half × Half)))

theorem pick_eq (hw : 0 < S.V.width) (p : Mark) (t u : Column) :
    (S.pick p).get (t,u) = S.gate.takeRow p u t := by
  rw [pick,Pack.tab_eq,Pick.section_eq,choose,Gate.takeRow]
  cases he : p u with
  | none =>
    simp only [Option.map_none,Option.getD_none,Radix.signed,Radix.bias]
    rw [Radix.limb_splash hw (by
      rw [Nat.shiftLeft_eq,one_mul]
      exact Nat.pow_lt_pow_right (by decide) (by omega)) (Shape.lt t)]
    simp [Nat.shiftLeft_eq]
  | some v =>
    simp only [Option.map_some,Option.getD_some]
    exact Pack.column_eq S.V t v

theorem raw_eq (hw : 0 < S.V.width) (p : Mark) (s t : Column) :
    (S.raw p).get (s,t) = S.gate.bill p s t := by
  rw [raw,Pack.plus_eq,Pack.mm_eq,Gate.bill]
  simp only [S.pick_eq hw]
  split
  · rfl
  · rw [Pack.zeros_eq]; rfl

theorem slot_eq (hw : 0 < S.V.width) (p : Mark) (x y : Slot) :
    (S.slot p).get (x,y) = Band.pull S.gate p x y := by
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  rw [slot,Pack.foldLegs_eq,Band.pull,← S.raw_eq hw]
  rfl

def test (S : Seam) : Bool :=
  decide (0 < S.N) && decide (0 < S.V.width) && dom S.R &&
    loop (fun t => ((S.raw some).column t).bounded (fun s =>
      if pos s = pos t then S.N else 0))

variable {S}

theorem checked (h : S.test = true) : 0 < S.V.width ∧ S.gate.Exact := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hn,hw⟩,hr⟩,ht⟩ := h
  refine ⟨hw,hn,dom_spec hr,fun s t => ?_⟩
  have he := Pack.bounded_eq (loop_eq ht t) s
  have hf : pos s = pos t ↔ s = t :=
    ⟨fun h => by simpa [Pick.section_eq] using congrArg (atIndex (X:=Column)) h,
      congrArg pos⟩
  rw [Pack.column_eq,S.raw_eq hw,Gate.bill] at he
  simp only [Gate.takeRow,Option.map_some,Option.getD_some,hf,ite_true] at he
  exact he

end Seam
end Nematic.Quilt
