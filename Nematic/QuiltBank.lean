module

public import Nematic.QuiltAxes

/-!
# Compressed verification of the two half-column transfer tables
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Quilt

open Strip

open Crate Crate.Shape

variable {D : Type} [Fintype D] [Shape D]

structure Bank (D : Type) where
  T : Pack ((D × D) × Column)
  r : Pack D
  R : Pack (D × D)
  N : ℤ

namespace Bank
variable (P : Bank D)

def band : Band D where
  T a s b := (P.T.column s).get (b,a)
  r := P.r.get
  R a c := P.R.get (a,c)
  N := P.N

def fragment (j : Bool) (s : Half) : Pack (D × (D × Half)) :=
  let f := fun w => P.T.column (Band.side j s w)
  let t := Pack.bind P.T.width f
  ⟨t.width,t.data⟩

theorem fragment_eq (j : Bool) (s w : Half) (b a : D) :
    (P.fragment j s).get (b,a,w) = P.band.T a (Band.side j s w) b := by
  let f := fun w => P.T.column (Band.side j s w)
  have he : (Pack.bind P.T.width f).get ((b,a),w) = P.band.T a (Band.side j s w) b := by
    rw [Pack.bind,Pack.tab_eq,Pick.section_eq]
    rfl
  refine Eq.trans ?_ he
  change Radix.signed _ _ (pos b + Shape.size D * (pos a + Shape.size D * pos w)) =
    Radix.signed _ _ (pos b + Shape.size D * pos a + Shape.size D * Shape.size D * pos w)
  rw [mul_add,← mul_assoc,← add_assoc]
  rfl

def wgt (i : ℕ) := Radix.signed P.r.width P.r.data (i % Shape.size D)

def bonus (x : Slot) : Pack (D × D) :=
  if x = (0,0) then P.R else Pack.zeros _

def block (j : Bool) (x : Slot) : Pack (D × D) :=
  ((P.fragment j x.1).rows (P.fragment j x.2) P.r.width P.wgt).plus (P.bonus x)

theorem bonus_eq (x : Slot) (b d : D) :
    (P.bonus x).get (b,d) = if x = (0,0) then P.band.R b d else 0 := by
  unfold bonus
  split
  · rfl
  · exact Pack.zeros_eq _

theorem side_empty (j : Bool) (s w : Half) :
    Band.side j s w = 0 ↔ s = 0 ∧ w = 0 := by
  have hz : (0:Column) = Strip.join (0:Half) (0:Half) := by
    funext a; cases a <;> rfl
  rw [hz]
  cases j <;> simp [Band.side,join_eq,and_comm]

theorem block_eq (j : Bool) (x : Slot) (b d : D) :
    (P.block j x).get (b,d) = P.band.arm j x b d := by
  rw [block,Pack.plus_eq,Pack.rows_eq _ _ P.r.width P.wgt (fun _ _ => Radix.signed_bound ..),
    P.bonus_eq,Fintype.sum_prod_type,Finset.sum_comm,Band.arm]
  simp only [Band.boundary,side_empty,Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun a _ => ?_
    have he : P.wgt (pos (a,w)) = P.band.r a := by
      change Radix.signed _ _ ((pos a+Shape.size D*pos w)%Shape.size D) = _
      rw [(Radix.address (Shape.lt a) _).1]
      rfl
    rw [P.fragment_eq,P.fragment_eq,he]
    ring
  · rcases x with ⟨s,t⟩
    by_cases hs : s=0 <;> by_cases ht : t=0 <;> simp [hs,ht]

end Bank
end Nematic.Quilt
