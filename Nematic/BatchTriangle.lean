module

public import Nematic.BatchStack

/-!
# Skipping blocks of zero columns in Gram factors
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Batch


open Radix Crate Diagram.Square Finset

/-- Checking one block before evaluating the outer products saves work for
    triangular factors. No particular order or rank is required. -/
def triangular (w n m p q a b j r : ℕ) : ℤ :=
  if 0 < p ∧ col p (n*32) a j = bias p p (n*32) then 0
  else addUp (fun i => stack w n p a j i * sample (w*n) m q b j i) r

theorem triangular_eq {w p r : ℕ} (hw : 0<w) (hp : p≤w) (hr : r≤32)
    (n m q a b j : ℕ) :
    triangular w n m p q a b j r =
      addUp (fun i => stack w n p a j i * sample (w*n) m q b j i) r := by
  unfold triangular
  split
  · next h =>
      rw [addUp_spec]
      symm
      apply sum_eq_zero
      intro i hi
      have hi' := (mem_range.mp hi).trans_le hr
      apply mul_eq_zero_of_left
      rw [stack_eq hw hp _ _ _ hi',line_spec hw hp,encode]
      apply sum_eq_zero
      intro l hl
      have hl' := mem_range.mp hl
      have he : l+n*i < n*32 := fits hl' hi'
      have hpow : (2:ℕ)^(p-1) < 2^p :=
        Nat.pow_lt_pow_right (by decide) (Nat.sub_lt h.1 (by decide))
      rw [signed,← digit_bank hl' hi',bank,digit_col hl',h.2,bias,
        Nat.shiftLeft_eq,one_mul,limb_splash h.1 hpow he]
      simp
  · rfl

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] [Shape X] [Shape Y] [Shape Z]

def triangularMM (a : Pack (X × Z)) (c : Pack (Y × Z)) : Pack (X × Y) :=
  let w := a.width+c.width+layers (Shape.size Z)+2
  let n := Shape.size X
  let m := Shape.size Y
  let k := Shape.size Z
  let f := triangular w n m a.width c.width a.data c.data
  ⟨w,write w w (n*m) (addUp (fun j => f j 32) (k/32) + f (k/32) (k%32))⟩

theorem triangularMM_eq (a : Pack (X × Z)) (c : Pack (Y × Z)) :
    triangularMM a c = a.mm c := by
  have hp : a.width ≤ a.width+c.width+layers (Shape.size Z)+2 := by omega
  have hw : 0 < a.width+c.width+layers (Shape.size Z)+2 := by omega
  rw [← stackedMM_eq]
  simp only [triangularMM,stackedMM,groupsOf32,triangular_eq hw hp le_rfl,
    triangular_eq hw hp (show Shape.size Z % 32 ≤ 32 by omega)]

variable {u : Heights} {d e : ℕ}

def triangle (a : Sheet u d) (c : Sheet u e) : Table8 d e :=
  ⟨fun s => triangularMM (a.line s) (c.line s),fun i j => triangularMM (a.plane i) (c.plane j)⟩

theorem triangle_ok (a : Sheet u d) (c : Sheet u e) : (triangle a c).Correct a c := by
  simp only [triangle,triangularMM_eq]
  exact table_ok a c

end Nematic.Batch
