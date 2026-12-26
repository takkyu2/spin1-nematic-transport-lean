module

public import Nematic.RightBandData

/-!
# Certified strip tensor, RightBand — Step1
-/

@[expose] public section
noncomputable section

namespace Nematic.Quilt.RightBand
open Crate Crate.Shape

set_option maxHeartbeats 0
set_option maxRecDepth 16384

theorem line1falsefalse0 : bill 1 false false (atIndex 0) = page.item gate (Book.denom state) 1 false false (atIndex 0) := by decide +kernel
theorem line1falsefalse1 : bill 1 false false (atIndex 1) = page.item gate (Book.denom state) 1 false false (atIndex 1) := by decide +kernel
theorem line1falsefalse2 : bill 1 false false (atIndex 2) = page.item gate (Book.denom state) 1 false false (atIndex 2) := by decide +kernel
theorem line1falsefalse3 : bill 1 false false (atIndex 3) = page.item gate (Book.denom state) 1 false false (atIndex 3) := by decide +kernel
theorem line1falsefalse4 : bill 1 false false (atIndex 4) = page.item gate (Book.denom state) 1 false false (atIndex 4) := by decide +kernel
theorem line1falsefalse5 : bill 1 false false (atIndex 5) = page.item gate (Book.denom state) 1 false false (atIndex 5) := by decide +kernel
theorem line1falsefalse6 : bill 1 false false (atIndex 6) = page.item gate (Book.denom state) 1 false false (atIndex 6) := by decide +kernel
theorem line1falsefalse7 : bill 1 false false (atIndex 7) = page.item gate (Book.denom state) 1 false false (atIndex 7) := by decide +kernel
theorem line1falsefalse8 : bill 1 false false (atIndex 8) = page.item gate (Book.denom state) 1 false false (atIndex 8) := by decide +kernel
theorem line1falsefalse : ∀ y : Ind, bill 1 false false y = page.item gate (Book.denom state) 1 false false y := by
  apply complete (fun y : Ind => bill 1 false false y = page.item gate (Book.denom state) 1 false false y)
  exact ⟨line1falsefalse0,line1falsefalse1,line1falsefalse2,line1falsefalse3,line1falsefalse4,line1falsefalse5,line1falsefalse6,line1falsefalse7,line1falsefalse8,trivial⟩

theorem line1falsetrue0 : bill 1 false true (atIndex 0) = page.item gate (Book.denom state) 1 false true (atIndex 0) := by decide +kernel
theorem line1falsetrue1 : bill 1 false true (atIndex 1) = page.item gate (Book.denom state) 1 false true (atIndex 1) := by decide +kernel
theorem line1falsetrue2 : bill 1 false true (atIndex 2) = page.item gate (Book.denom state) 1 false true (atIndex 2) := by decide +kernel
theorem line1falsetrue3 : bill 1 false true (atIndex 3) = page.item gate (Book.denom state) 1 false true (atIndex 3) := by decide +kernel
theorem line1falsetrue4 : bill 1 false true (atIndex 4) = page.item gate (Book.denom state) 1 false true (atIndex 4) := by decide +kernel
theorem line1falsetrue5 : bill 1 false true (atIndex 5) = page.item gate (Book.denom state) 1 false true (atIndex 5) := by decide +kernel
theorem line1falsetrue6 : bill 1 false true (atIndex 6) = page.item gate (Book.denom state) 1 false true (atIndex 6) := by decide +kernel
theorem line1falsetrue7 : bill 1 false true (atIndex 7) = page.item gate (Book.denom state) 1 false true (atIndex 7) := by decide +kernel
theorem line1falsetrue8 : bill 1 false true (atIndex 8) = page.item gate (Book.denom state) 1 false true (atIndex 8) := by decide +kernel
theorem line1falsetrue : ∀ y : Ind, bill 1 false true y = page.item gate (Book.denom state) 1 false true y := by
  apply complete (fun y : Ind => bill 1 false true y = page.item gate (Book.denom state) 1 false true y)
  exact ⟨line1falsetrue0,line1falsetrue1,line1falsetrue2,line1falsetrue3,line1falsetrue4,line1falsetrue5,line1falsetrue6,line1falsetrue7,line1falsetrue8,trivial⟩

theorem line1truefalse0 : bill 1 true false (atIndex 0) = page.item gate (Book.denom state) 1 true false (atIndex 0) := by decide +kernel
theorem line1truefalse1 : bill 1 true false (atIndex 1) = page.item gate (Book.denom state) 1 true false (atIndex 1) := by decide +kernel
theorem line1truefalse2 : bill 1 true false (atIndex 2) = page.item gate (Book.denom state) 1 true false (atIndex 2) := by decide +kernel
theorem line1truefalse3 : bill 1 true false (atIndex 3) = page.item gate (Book.denom state) 1 true false (atIndex 3) := by decide +kernel
theorem line1truefalse4 : bill 1 true false (atIndex 4) = page.item gate (Book.denom state) 1 true false (atIndex 4) := by decide +kernel
theorem line1truefalse5 : bill 1 true false (atIndex 5) = page.item gate (Book.denom state) 1 true false (atIndex 5) := by decide +kernel
theorem line1truefalse6 : bill 1 true false (atIndex 6) = page.item gate (Book.denom state) 1 true false (atIndex 6) := by decide +kernel
theorem line1truefalse7 : bill 1 true false (atIndex 7) = page.item gate (Book.denom state) 1 true false (atIndex 7) := by decide +kernel
theorem line1truefalse8 : bill 1 true false (atIndex 8) = page.item gate (Book.denom state) 1 true false (atIndex 8) := by decide +kernel
theorem line1truefalse : ∀ y : Ind, bill 1 true false y = page.item gate (Book.denom state) 1 true false y := by
  apply complete (fun y : Ind => bill 1 true false y = page.item gate (Book.denom state) 1 true false y)
  exact ⟨line1truefalse0,line1truefalse1,line1truefalse2,line1truefalse3,line1truefalse4,line1truefalse5,line1truefalse6,line1truefalse7,line1truefalse8,trivial⟩

theorem line1truetrue0 : bill 1 true true (atIndex 0) = page.item gate (Book.denom state) 1 true true (atIndex 0) := by decide +kernel
theorem line1truetrue1 : bill 1 true true (atIndex 1) = page.item gate (Book.denom state) 1 true true (atIndex 1) := by decide +kernel
theorem line1truetrue2 : bill 1 true true (atIndex 2) = page.item gate (Book.denom state) 1 true true (atIndex 2) := by decide +kernel
theorem line1truetrue3 : bill 1 true true (atIndex 3) = page.item gate (Book.denom state) 1 true true (atIndex 3) := by decide +kernel
theorem line1truetrue4 : bill 1 true true (atIndex 4) = page.item gate (Book.denom state) 1 true true (atIndex 4) := by decide +kernel
theorem line1truetrue5 : bill 1 true true (atIndex 5) = page.item gate (Book.denom state) 1 true true (atIndex 5) := by decide +kernel
theorem line1truetrue6 : bill 1 true true (atIndex 6) = page.item gate (Book.denom state) 1 true true (atIndex 6) := by decide +kernel
theorem line1truetrue7 : bill 1 true true (atIndex 7) = page.item gate (Book.denom state) 1 true true (atIndex 7) := by decide +kernel
theorem line1truetrue8 : bill 1 true true (atIndex 8) = page.item gate (Book.denom state) 1 true true (atIndex 8) := by decide +kernel
theorem line1truetrue : ∀ y : Ind, bill 1 true true y = page.item gate (Book.denom state) 1 true true y := by
  apply complete (fun y : Ind => bill 1 true true y = page.item gate (Book.denom state) 1 true true y)
  exact ⟨line1truetrue0,line1truetrue1,line1truetrue2,line1truetrue3,line1truetrue4,line1truetrue5,line1truetrue6,line1truetrue7,line1truetrue8,trivial⟩

theorem cost1 : ∀ v f s, bill 1 v f s = page.item gate (Book.denom state) 1 v f s :=
  bool_pair (bool_pair line1falsefalse line1falsetrue) (bool_pair line1truefalse line1truetrue)

end Nematic.Quilt.RightBand
