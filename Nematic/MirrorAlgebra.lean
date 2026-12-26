module

public import Nematic.MirrorStationarity

/-!
# Local algebra and propagation through the internal generator
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.RP

open Matrix
open scoped ComplexOrder MatrixOrder

variable {I : ℕ → Type} [∀ n, Fintype (I n)] {R : Type}
  {G : ∀ n, Generator (I n) R} {A B X Y : Family I}

inductive LocalPoly (T : Family I → Prop) : Family I → Prop
  | one : LocalPoly T 1
  | atom {A : Family I} : T A → LocalPoly T A
  | add {A B : Family I} : LocalPoly T A → LocalPoly T B → LocalPoly T (A+B)
  | scale (t : ℝ) {A : Family I} : LocalPoly T A → LocalPoly T (t • A)
  | mul {A B : Family I} : LocalPoly T A → LocalPoly T B → LocalPoly T (A*B)
  | eq {A B : Family I} : LocalPoly T A → (∀ᶠ n in atTop, A n = B n) → LocalPoly T B

variable {T : Family I → Prop}

structure Core (G : ∀ n, Generator (I n) R) (T : Family I → Prop) : Prop extends Surface G where
  act : ∀ A, T A → Acts G A
  adj : ∀ A, T A → LocalPoly T (star A)
  delta : ∀ A, T A → LocalPoly T (deriv G A)

theorem LocalPoly.zero : LocalPoly T 0 := by
  simpa using LocalPoly.scale 0 (LocalPoly.one (T:=T))

theorem LocalPoly.sub (ha : LocalPoly T A) (hb : LocalPoly T B) : LocalPoly T (A-B) := by
  simpa [sub_eq_add_neg] using ha.add (hb.scale (-1))

theorem LocalPoly.sum {α : Type} (s : Finset α) {f : α → Family I}
    (h : ∀ i ∈ s, LocalPoly T (f i)) : LocalPoly T (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using LocalPoly.zero (T:=T)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

theorem LocalPoly.acts (ha : LocalPoly T A) (h : Core G T) : Acts G A := by
  induction ha with
  | one => exact .one _
  | atom a => exact h.act _ a
  | add _ _ u v => exact u.add h.toSurface v
  | mul _ _ u v => exact u.mul v
  | scale t _ u => exact u.scale h.toSurface _
  | eq _ e u => exact u.of_eventuallyEq e

theorem LocalPoly.adjoint (ha : LocalPoly T A) (h : Core G T) : LocalPoly T (star A) := by
  induction ha with
  | one => simpa using LocalPoly.one (T:=T)
  | atom a => exact h.adj _ a
  | add _ _ u v => rw [star_add]; exact u.add v
  | mul _ _ u v => rw [star_mul]; exact v.mul u
  | scale t _ u => simpa using u.scale t
  | eq _ e u => exact u.eq (e.mono fun _ he => congrArg star he)

theorem LocalPoly.delta (ha : LocalPoly T A) (h : Core G T) : LocalPoly T (deriv G A) := by
  induction ha with
  | one => exact LocalPoly.zero.eq (Eventually.of_forall fun _ => by simp [deriv,bracket])
  | atom a => exact h.delta _ a
  | add _ _ u v =>
    exact (u.add v).eq (Eventually.of_forall fun _ => by simp [deriv,bracket,mul_add,add_mul]; abel)
  | mul a b u v =>
    exact ((u.mul b).add (a.mul v)).eq (Eventually.of_forall fun _ => (bracket_mul ..).symm)
  | scale t _ u =>
    exact (u.scale t).eq (Eventually.of_forall fun _ =>
      by simp only [deriv,bracket,Pi.smul_apply,smul_sub,smul_mul_assoc,mul_smul_comm])
  | eq _ e u => exact u.eq (e.mono fun n he => congrArg (bracket (G n).H) he)

theorem Null.delta (hn : Null X A) (hx : Near G X) (h : Core G T) (ha : LocalPoly T A) :
    Null X (deriv G A) :=
  hn.station hx (ha.acts h) ((ha.adjoint h).acts h) ((ha.delta h).acts h)
    (((ha.delta h).adjoint h).acts h) (((ha.delta h).delta h).acts h).bound

def Mult (T : Family I → Prop) (X A : Family I) :=
  LocalPoly T A ∧ ∀ B, LocalPoly T B → Null X B → Null X (A*B)

namespace Mult

theorem one (X : Family I) : Mult T X 1 := ⟨.one,fun _ _ h => by rwa [one_mul]⟩

theorem mul (ha : Mult T X A) (hb : Mult T X B) : Mult T X (A*B) :=
  ⟨ha.1.mul hb.1,fun C hc hn => by rw [mul_assoc]; exact ha.2 _ (hb.1.mul hc) (hb.2 _ hc hn)⟩

theorem add (ha : Mult T X A) (hx : Near G X) (hb : Mult T X B) : Mult T X (A+B) :=
  ⟨ha.1.add hb.1,fun _ hc hn => by rw [add_mul]; exact (ha.2 _ hc hn).add hx (hb.2 _ hc hn)⟩

theorem sub (ha : Mult T X A) (hx : Near G X) (hb : Mult T X B) : Mult T X (A-B) :=
  ⟨ha.1.sub hb.1,fun _ hc hn => by rw [sub_mul]; exact (ha.2 _ hc hn).sub hx (hb.2 _ hc hn)⟩

theorem scale (ha : Mult T X A) (hx : Near G X) (t : ℝ) : Mult T X (t • A) :=
  ⟨ha.1.scale t,fun _ hc hn => by rw [smul_mul_assoc]; exact (ha.2 _ hc hn).scale hx t⟩

theorem eq (ha : Mult T X A) (he : ∀ᶠ n in atTop, A n = B n) : Mult T X B :=
  ⟨ha.1.eq he,fun _ hc hn => (ha.2 _ hc hn).of_eventuallyEq (he.mono fun _ e => by simp [e])⟩

theorem delta (ha : Mult T X A) (hx : Near G X) (h : Core G T) : Mult T X (deriv G A) := by
  refine ⟨ha.1.delta h,?_⟩
  intro B hb hn
  have hh := ((ha.2 _ hb hn).delta hx h (ha.1.mul hb)).sub hx
    (ha.2 _ (hb.delta h) (hn.delta hx h hb))
  exact hh.of_eventuallyEq (Eventually.of_forall fun n =>
    by simp only [deriv,Pi.sub_apply,Pi.mul_apply,bracket_mul,add_sub_cancel_right])

theorem cross (ha : LocalPoly T A) (hx : Near G X) (h : Core G T) (hc : Crossing G A) :
    Mult T X A :=
  ⟨ha,fun _ hb hn => hn.left hx (hb.acts h) hc (ha.acts h).bound⟩

theorem sum (hx : Near G X) {α : Type} (s : Finset α) {f : α → Family I}
    (h : ∀ i ∈ s, Mult T X (f i)) : Mult T X (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (one (T:=T) X).scale hx 0
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add hx
      (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

end Mult

end Nematic.RP
