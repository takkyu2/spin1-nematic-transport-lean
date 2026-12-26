module

public import Nematic.QuiltCheck

/-!
# Nine-by-nine tiles of the one- and two-column density matrices
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Quilt

open Strip

open Crate Crate.Shape

variable {D : Type} [Fintype D] [Shape D]

abbrev Work (D : Type) := Half → Half → Pack (D × D)

def pane (A : Work D) (w : ℕ) (b : Half) :=
  (Pack.bind w (fun a => A a b)).flip

def Width (A : Work D) (w : ℕ) := ∀ a b, (A a b).width = w

def widths (A : Work D) (w : ℕ) :=
  loop (fun b => Pack.uniform w (fun a => A a b))

omit [Fintype D] [Shape D] in
theorem widths_spec {A : Work D} {w : ℕ} (h : widths A w = true) : Width A w :=
  fun a b => eq_of_beq (loop_eq (loop_eq h b) a)

theorem pane_eq {A : Work D} {w : ℕ} (hw : Width A w) (a b : Half) (i j : D) :
    (pane A w b).get (a,i,j) = (A a b).get (i,j) := by
  rw [pane,Pack.flip_eq,Pack.bind,Pack.tab_eq,Pick.section_eq,Pack.get,hw]

namespace Bank
variable {P : Bank D} {L : Ledger D}

def parts (P : Bank D) : Work D := fun a b => P.T.column (Strip.join a b)

def ends (L : Ledger D) (j : Bool) : Work D := fun a b => L j (a,b)

def wt (P : Bank D) (i : ℕ) : ℤ :=
  P.wgt i * Radix.signed P.r.width P.r.data (i / Shape.size D)

theorem wt_bound (P : Bank D) (i : ℕ) : |P.wt i| ≤ 2^(P.r.width+P.r.width) := by
  rw [wt,abs_mul,pow_add]
  exact mul_le_mul (Radix.signed_bound ..) (Radix.signed_bound ..) (abs_nonneg _) (by positivity)

def face (P : Bank D) (y : Slot) : Pack Slot :=
  (pane P.parts P.T.width y.1).rows (pane P.parts P.T.width y.2)
    (P.r.width+P.r.width) P.wt

def long (L : Ledger D) (j : Bool) (w : ℕ) (y : Slot) : Pack Slot :=
  (pane (ends L j) w y.1).mm (pane (ends L j) w y.2)

theorem face_eq (P : Bank D) (x y : Slot) :
    (P.face y).get x =
      ∑ b, (∑ a, P.band.r a * (P.band.T a (Strip.join x.1 y.1) b *
        P.band.T a (Strip.join x.2 y.2) b)) * P.band.r b := by
  have hw : Width P.parts P.T.width := fun _ _ => rfl
  rcases x with ⟨x,z⟩
  rw [face,Pack.rows_eq _ _ _ P.wt (fun i _ => P.wt_bound i),Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [pane_eq hw,pane_eq hw]
  have he : P.wt (pos (b,a)) = P.band.r b * P.band.r a := by
    change P.wgt (pos b + Shape.size D * pos a) *
      Radix.signed _ _ ((pos b+Shape.size D*pos a)/Shape.size D) = _
    rw [wgt,(Radix.address (Shape.lt b) _).1,(Radix.address (Shape.lt b) _).2]
    rfl
  rw [he]
  simp only [parts,band]
  ring

theorem long_eq {w : ℕ} {j : Bool} (h : P.LedgerOK L)
    (hw : Width (ends L j) w) (x y : Slot) :
    (long L j w (x.2,y.2)).get (x.1,y.1) = P.band.run j x y := by
  rw [long,Pack.mm_eq,Fintype.sum_prod_type,Band.run]
  simp only [pane_eq hw,ends,h.read]


theorem center_eq (P : Bank D) (x y : Slot) :
    P.band.center x y =
      ((P.face y).get x + if x = (0,0) ∧ y = (0,0) then P.band.spare else 0) * P.N := by
  have hz : (0:Column) = Strip.join (0:Half) (0:Half) := by
    funext a; cases a <;> rfl
  rw [Band.center,P.face_eq]
  simp only [Band.boundary,add_mul,Finset.sum_add_distrib,hz,join_eq]
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  simp only [Prod.mk.injEq,and_assoc,and_left_comm]
  by_cases ha : a=0 <;> by_cases hb : b=0 <;> by_cases hc : c=0 <;> by_cases hd : d=0 <;>
    simp [ha,hb,hc,hd,Band.spare,mul_comm (P.band.R _ _),show P.band.N = P.N from rfl]

end Bank

structure Book where
  body : Pack (Slot × Slot)
  across : Bool → Pack (Slot × Slot)
  border : Bool → Pack Slot

namespace Book

variable {P : Bank D} {L : Ledger D} {V : Book}

def Valid (V : Book) (P : Bank D) : Prop :=
  (∀ x y, V.body.get (x,y) = P.band.center x y) ∧
  (∀ j x y, (V.across j).foldLegs.get (x,y) = P.band.run j x y) ∧
  ∀ j x, (V.border j).get x = P.band.endpt j x

variable [Pick D]

def borderCheck (V : Book) (P : Bank D) (L : Ledger D) (j : Bool) :=
  (V.border j).bounded (fun x =>
    total (fun b => (L j x).get (b,b) * P.r.get b) * P.N)

def bodyCheck (V : Book) (P : Bank D) (u : Pack (Slot × Slot)) : Bool :=
  let q := total (fun b => P.r.get b * P.R.get (b,b))
  loop (fun y : Slot => (V.body.column y).bounded (fun x =>
    ((u.column y).get x + if x = (0,0) ∧ y = (0,0) then q else 0)*P.N))

theorem validate {w : ℕ} {u : Pack (Slot × Slot)} (h : P.LedgerOK L)
    (hh : ∀ j, widths (Bank.ends L j) w = true)
    (hf : ∀ y, (u.column y).same (P.face y) = true)
    (hp : ∀ j y, ((V.across j).column y).same (Bank.long L j w y) = true)
    (hv : V.bodyCheck P u = true)
    (hb : ∀ j, V.borderCheck P L j = true) : V.Valid P := by
  refine ⟨fun x y => ?_,fun j x y => ?_,fun j x => ?_⟩
  · simp only [bodyCheck] at hv
    have hx := Pack.bounded_eq (loop_eq hv y) x
    rw [Pack.column_eq,Pack.same_spec (hf y)] at hx
    rw [hx,P.center_eq]
    simp only [total_eq,Band.spare,Bank.band]
  · rcases x with ⟨a,b⟩
    rcases y with ⟨c,d⟩
    rw [Pack.foldLegs_eq,← Pack.column_eq,Pack.same_spec (hp j (b,d))]
    exact Bank.long_eq h (widths_spec (hh j)) (a,b) (c,d)
  · rw [Pack.bounded_eq (hb j),total_eq,Band.endpt]
    simp only [h.read,Bank.band]

end Book
end Nematic.Quilt
