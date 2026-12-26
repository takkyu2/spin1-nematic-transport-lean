module

public import Nematic.Model

/-!
# Closed space-time wiring and the zero-time slice
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Loops

open Matrix

variable {X : Type} {E : Bonds X} {n : ℕ}

theorem same {w : History E n} {z t : Node X n} (h : Arc w z t) : line w z = line w t :=
  Quotient.sound (Relation.EqvGen.rel _ _ h)

abbrev Path (X : Type) (n : ℕ) := Fin (n+1) → Config X
def follows (w : History E n) (s : Path X n) :=
  ∀ t : Fin n, joinOK (w t) (s t.castSucc) (s t.succ)
def closed (w : History E n) (s : Path X n) :=
  s 0 = s (Fin.last n) ∧ follows w s

theorem along {w : History E n} {s : Path X n} (h : closed w s)
    {z t : Node X n} (he : Arc w z t) : s z.1 z.2 = s t.1 t.2 := by
  cases he with
  | close x => exact congrFun h.1 x
  | straight t x hx hy => exact (h.2 t).1 _ hx hy
  | crossL t hb => exact ((ite_eq_left hb).mp (h.2 t).2).1
  | crossR t hb => exact ((ite_eq_left hb).mp (h.2 t).2).2
  | bottom t hb => exact ((ite_eq_right (by simp [hb] : ¬ (w t).2 = true)).mp (h.2 t).2).1
  | top t hb => exact ((ite_eq_right (by simp [hb] : ¬ (w t).2 = true)).mp (h.2 t).2).2

theorem compatible {w : History E n} {s : Path X n} (h : closed w s)
    {z t : Node X n} (he : Relation.EqvGen (Arc w) z t) : s z.1 z.2 = s t.1 t.2 := by
  induction he with
  | rel _ _ h' => exact along h h'
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

def paint (w : History E n) (c : Loop w → C) : Path X n :=
  fun t x => c (line w (t,x))

theorem paint_closed (w : History E n) (c : Loop w → C) : closed w (paint w c) := by
  refine ⟨funext fun x => congrArg c (same (.close x)),fun t =>
    ⟨fun x hx hy => congrArg c (same (.straight t x hx hy)),?_⟩⟩
  cases hb : (w t).2
  · exact ⟨congrArg c (same (.bottom t hb)),congrArg c (same (.top t hb))⟩
  · exact ⟨congrArg c (same (.crossL t hb)),congrArg c (same (.crossR t hb))⟩

def colouring (w : History E n) : (Loop w → C) ≃ {s : Path X n // closed w s} where
  toFun c := ⟨paint w c,paint_closed w c⟩
  invFun s := Quotient.lift (s:=Relation.EqvGen.setoid (Arc w))
    (fun z => s.val z.1 z.2) (fun _ _ => compatible s.property)
  left_inv c := by
    funext z
    refine Quotient.inductionOn (s:=Relation.EqvGen.setoid (Arc w)) z (fun _ => ?_)
    rfl
  right_inv _ := by rfl

variable [Fintype X]

theorem fraction_nonneg (w : History E n) (γ : Loop w) : 0 ≤ fraction w γ := by
  unfold fraction
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split <;> norm_num)

theorem fraction_total [Nonempty X] (w : History E n) : ∑ γ, fraction w γ = 1 := by
  simp only [fraction,← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [(Fintype.card_pos (α:=X)).ne']

end Nematic.Loops
