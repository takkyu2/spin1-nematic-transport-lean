module

public import Nematic.BatchGram
public import Nematic.RadixCancel

/-!
# Assembling rectangular tiles in a common Gram form
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Batch

open Radix
open Diagram

open Finset

structure Frame where
  α : Type
  enum : Fintype α
  probe : α → Drawing
  amplitude : ℕ → α → ℝ

attribute [instance] Frame.enum

abbrev Form := Drawing → Drawing → ℝ

structure Positive (M : Form) : Prop where
  symm : ∀ a b, M a b = M b a
  nonneg : ∀ {ι : Type} [Fintype ι] (a : ι → Drawing) (x : ι → ℝ),
    0 ≤ ∑ i, ∑ j, x i * x j * M (a i) (a j)

theorem kernel_pos {ω : State} (h : Local ω) (r : ℕ) : Positive (kernel ω r) :=
  ⟨kernel_symm h r, fun a x => kernel_nn h r a x⟩

def Frame.join (a b : Frame) : Frame :=
  ⟨a.α ⊕ b.α, inferInstance, Sum.elim a.probe b.probe,
    fun z => Sum.elim (a.amplitude z) (b.amplitude z)⟩

def amount (M : Form) (t : ℕ) (a b : Frame) :=
  ∑ z ∈ range t, ∑ j : b.α, ∑ i : a.α, a.amplitude z i * b.amplitude z j *
    M (a.probe i) (b.probe j)

variable {M : Form} {w b t : ℕ} {v : ℕ → ℝ}
  {a c e : Frame} {x y p : Panel}

theorem amount_symm (h : Positive M) (a c : Frame) :
    amount M t a c = amount M t c a := by
  refine sum_congr rfl fun z _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [mul_comm (a.amplitude _ _), h.symm]

theorem amount_leg (M : Form) (t : ℕ) (a c e : Frame) :
    amount M t a (c.join e) = amount M t a c + amount M t a e := by
  unfold amount
  rw [← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  change (∑ j : c.α ⊕ e.α, ∑ i : a.α, a.amplitude z i * Sum.elim (c.amplitude z)
    (e.amplitude z) j * M (a.probe i) (Sum.elim c.probe e.probe j)) = _
  rw [Fintype.sum_sum_type]
  rfl

theorem amount_square (h : Positive M) (t : ℕ) (a c : Frame) :
    amount M t (a.join c) (a.join c) =
      amount M t a a + (amount M t a c + amount M t a c) + amount M t c c := by
  rw [amount_leg,amount_symm h _ a,amount_symm h _ c,amount_leg,amount_leg,
    amount_symm h c a]
  ring

theorem amount_nn (h : Positive M) (a : Frame) (t : ℕ) :
    0 ≤ amount M t a a := by
  apply sum_nonneg
  intro z _
  rw [sum_comm]
  exact h.nonneg _ _

def Earns (M : Form) (v : ℕ → ℝ) (w b t : ℕ) (p : Panel) (a c : Frame) :=
  p.cost w b v = amount M t a c

theorem Earns.check {s : Sorting} (h : Earns M v w b t x a c) (hz : x.check w b p s = true) :
    Earns M v w b t p a c :=
  (x.checked hz v).symm.trans h

theorem Earns.join (hx : Earns M v w b t x a c) (hy : Earns M v w b t y a e) :
    Earns M v w b t (x.link w y) a (c.join e) := by
  unfold Earns at *
  rw [Panel.link_cost,hx,hy,amount_leg]

theorem Earns.symm (hx : Earns M v w b t x a c) (hm : Positive M) :
    Earns M v w b t x c a :=
  Eq.trans hx (amount_symm hm a c)

theorem Earns.square (hx : Earns M v w b t x a a) (hy : Earns M v w b t y a c)
    (hp : Earns M v w b t p c c) (hm : Positive M) :
    Earns M v w b t ((x.link w (y.link w y)).link w p) (a.join c) (a.join c) := by
  unfold Earns at *
  rw [Panel.link_cost,Panel.link_cost,Panel.link_cost,hx,hy,hp,amount_square hm]

theorem Earns.nonneg (hx : Earns M v w b t x a a) (hm : Positive M) :
    0 ≤ x.cost w b v := (amount_nn hm a t).trans_eq (Eq.symm hx)

end Nematic.Batch
