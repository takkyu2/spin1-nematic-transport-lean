module

public import Nematic.MirrorActions

/-!
# The null space of the limiting reflected kernel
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

structure Near (G : ∀ n, Generator (I n) R) (X : Family I) : Prop extends Surface G where
  pos : ∀ n, (X n).PosSemidef
  light : Light X
  low : Low G X

def Null (X A : Family I) := Vanishes (fun n => gram (X n) (A n) (A n))

theorem Null.adj (h : Null X A) : Null X (star A) := by
  change Vanishes (fun n => gram (X n) (A n)ᴴ (A n)ᴴ)
  simp only [gram_adjoint]
  exact h

theorem Null.of_eventuallyEq (h : Null X A) (he : ∀ᶠ n in atTop, A n = B n) : Null X B :=
  Vanishes.congr h (he.mono fun _ h => by rw [h])

theorem Null.scale (h : Null X A) (hx : Near G X) (t : ℝ) : Null X (t • A) := by
  apply ((Vanishes.mul h t).mul t).congr
  filter_upwards with n
  rw [Pi.smul_apply,(gram_pos (hx.pos n)).scale,(gram_pos (hx.pos n)).scale']

theorem Null.add (h : Null X A) (hx : Near G X) (k : Null X B) : Null X (A+B) :=
  ((Vanishes.mul h 2).add (Vanishes.mul k 2)).squeeze (fun n => (gram_pos (hx.pos n)).nn _)
    (Eventually.of_forall fun n => (gram_pos (hx.pos n)).sum_le _ _)

theorem Null.sub (h : Null X A) (hx : Near G X) (k : Null X B) : Null X (A-B) := by
  simpa [sub_eq_add_neg] using h.add hx (k.scale hx (-1))

theorem Near.diag (h : Near G X) (ha : Bounded A) :
    Limited (fun n => gram (X n) (A n) (A n)) :=
  ((ha.right (ha.left h.light)).pair h.light).of_le (Eventually.of_forall fun _ => le_abs_self _)

theorem Null.pair (h : Null X A) (hx : Near G X) (hb : Bounded B) :
    Vanishes (fun n => gram (X n) (A n) (B n)) :=
  cross_zero (b:=fun n => gram (X n)) (fun n => gram_pos (hx.pos n)) h (hx.diag hb)

theorem Null.left (h : Null X A) (hx : Near G X) (ha : Acts G A)
    (hb : Crossing G B) (hc : Bounded B) : Null X (B*A) := by
  let Y : Family I := fun n => sandwich (A n) (X n) (A n)
  have hy (n) : (Y n).PosSemidef := (hx.pos n).mul_mul_conjTranspose_same _
  have he : Vanishes (fun n => hs (X n) (Y n)) :=
    Vanishes.congr h (Eventually.of_forall fun _ => hs_pos.sym _ _)
  have hv := cross_vanish hx.good hx.pos hy hx.light
    (ha.bound.right (ha.bound.left hx.light)) hx.low
    (ha.sand ha hx.light hx.low.limited) hb hc he
  refine hv.congr (Eventually.of_forall fun n => ?_)
  simp only [Y,sandwich,gram,Pi.mul_apply,conjTranspose_mul,Matrix.mul_assoc]

theorem Null.right (h : Null X A) (hx : Near G X) (ha : Acts G (star A))
    (hb : Crossing G B) (hc : Bounded B) : Null X (A*B) := by
  have hj := (h.adj.left hx ha hb hc).adj
  obtain ⟨b,_,he⟩ := hb
  apply Vanishes.congr hj
  filter_upwards [he] with n hn
  obtain ⟨i,hi,_,hi'⟩ := hn
  have hr := (hx.good n).ch i hi
  rw [hi'] at hr
  change gram (X n) (B n * (A n)ᴴ)ᴴ (B n * (A n)ᴴ)ᴴ =
    gram (X n) (A n * B n) (A n * B n)
  rcases hr with hr|hr <;> simp [hr,gram,sandwich,hs]

end Nematic.RP
