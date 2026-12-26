module

public import Nematic.WireOrbit

/-!
# Four one-dimensional characters and a planar channel
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Diagram.Square

open Finset


abbrev Sign := Bool × Bool

def bit (b : Bool) : ℤ := if b then -1 else 1

def char (g : G) (s : Sign) : ℤ :=
  bit ((s.1 && (g.2.1 ^^ g.2.2)) ^^ (s.2 && g.1))

def coeff (g : G) (i : Bool) := bit (flipAt g (perm g i))

theorem char_mul : ∀ g h s, char g s * char (comp g h) s = char h s := by decide +kernel
theorem coeff_mul : ∀ g h i, coeff g (perm g i) * coeff (comp g h) (perm g i) = coeff h i := by
  decide +kernel
theorem perm_self : ∀ g i, perm g (perm g i) = i := by decide +kernel
theorem perm_mul : ∀ g h i, perm (comp g h) (perm g i) = perm h i := by decide +kernel

def twist (g : G) : Bool ≃ Bool :=
  ⟨perm g,perm g,perm_self g,perm_self g⟩

structure Heights where
  line : Sign → ℕ
  plane : ℕ

variable {u : Heights}

abbrev Row (u : Heights) := (Σ s, Fin (u.line s)) ⊕ (Bool × Fin u.plane)

structure Ray (u : Heights) where
  line : ∀ s, Fin (u.line s) → ℤ
  plane : Bool → Fin u.plane → ℤ

def Ray.column (a : Ray u) (g : G) : Row u → ℤ :=
  Sum.elim (fun i => char g i.1 * a.line i.1 i.2)
    (fun i => coeff g i.1 * a.plane (perm g i.1) i.2)

def price (a b : Ray u) (h : G) : ℤ :=
  (∑ s, char h s * ∑ z, a.line s z * b.line s z) +
  ∑ i, coeff h i * ∑ z, a.plane i z * b.plane (perm h i) z

theorem pair (a b : Ray u) (g h : G) :
    ∑ z, a.column g z * b.column (comp g h) z = price a b h := by
  rw [Fintype.sum_sum_type,price]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [Fintype.sum_sigma]
    refine sum_congr rfl fun s _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [Ray.column,Sum.elim_inl]
    rw [mul_mul_mul_comm,char_mul]
  rw [Fintype.sum_prod_type,← Equiv.sum_comp (twist g)]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun z _ => ?_
  simp only [Ray.column,Sum.elim_inr,twist,Equiv.coe_fn_mk,perm_self,perm_mul]
  rw [mul_mul_mul_comm,coeff_mul]

end Nematic.Diagram.Square
