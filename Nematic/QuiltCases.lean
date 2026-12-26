module

public import Nematic.QuiltScore

/-!
# Stitching separately checked tensor slices
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Quilt

open Strip

open Crate Crate.Shape


def Cases {X : Type} [Fintype X] [Shape X] [Pick X] (P : X → Prop) : ℕ → ℕ → Prop
  | 0, _ => True
  | n+1, j => P (atIndex j) ∧ Cases P n (j+1)

variable {X : Type} [Fintype X] [Shape X] [Pick X] {P : X → Prop}

theorem cases_spec {n j : ℕ} (h : Cases P n j) (i : ℕ) (hl : j ≤ i) (hu : i < j+n) :
    P (atIndex i) := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    rw [Cases] at h
    rcases eq_or_lt_of_le hl with rfl|ht
    · exact h.1
    · exact ih h.2 ht (by omega)

theorem complete (P : X → Prop) (h : Cases P (Shape.size X) 0) : ∀ i, P i := by
  intro i
  simpa only [Pick.section_eq] using
    cases_spec h (pos i) (by omega) (by simpa using Shape.lt i)

theorem bool_pair {P : Bool → Prop} (h₀ : P false) (h₁ : P true) : ∀ i, P i := by
  rintro (_|_) <;> assumption

end Nematic.Quilt
