module

public import Nematic.RightBandData

/-!
# Certified strip tensor, RightBand — Step2
-/

@[expose] public section
noncomputable section

namespace Nematic.Quilt.RightBand
open Crate Crate.Shape

set_option maxHeartbeats 0
set_option maxRecDepth 16384

theorem line2falsefalse0 : bill 2 false false (atIndex 0) = page.item gate (Book.denom state) 2 false false (atIndex 0) := by decide +kernel
theorem line2falsefalse1 : bill 2 false false (atIndex 1) = page.item gate (Book.denom state) 2 false false (atIndex 1) := by decide +kernel
theorem line2falsefalse2 : bill 2 false false (atIndex 2) = page.item gate (Book.denom state) 2 false false (atIndex 2) := by decide +kernel
theorem line2falsefalse3 : bill 2 false false (atIndex 3) = page.item gate (Book.denom state) 2 false false (atIndex 3) := by decide +kernel
theorem line2falsefalse4 : bill 2 false false (atIndex 4) = page.item gate (Book.denom state) 2 false false (atIndex 4) := by decide +kernel
theorem line2falsefalse5 : bill 2 false false (atIndex 5) = page.item gate (Book.denom state) 2 false false (atIndex 5) := by decide +kernel
theorem line2falsefalse6 : bill 2 false false (atIndex 6) = page.item gate (Book.denom state) 2 false false (atIndex 6) := by decide +kernel
theorem line2falsefalse7 : bill 2 false false (atIndex 7) = page.item gate (Book.denom state) 2 false false (atIndex 7) := by decide +kernel
theorem line2falsefalse8 : bill 2 false false (atIndex 8) = page.item gate (Book.denom state) 2 false false (atIndex 8) := by decide +kernel
theorem line2falsefalse : ∀ y : Ind, bill 2 false false y = page.item gate (Book.denom state) 2 false false y := by
  apply complete (fun y : Ind => bill 2 false false y = page.item gate (Book.denom state) 2 false false y)
  exact ⟨line2falsefalse0,line2falsefalse1,line2falsefalse2,line2falsefalse3,line2falsefalse4,line2falsefalse5,line2falsefalse6,line2falsefalse7,line2falsefalse8,trivial⟩

theorem line2falsetrue0 : bill 2 false true (atIndex 0) = page.item gate (Book.denom state) 2 false true (atIndex 0) := by decide +kernel
theorem line2falsetrue1 : bill 2 false true (atIndex 1) = page.item gate (Book.denom state) 2 false true (atIndex 1) := by decide +kernel
theorem line2falsetrue2 : bill 2 false true (atIndex 2) = page.item gate (Book.denom state) 2 false true (atIndex 2) := by decide +kernel
theorem line2falsetrue3 : bill 2 false true (atIndex 3) = page.item gate (Book.denom state) 2 false true (atIndex 3) := by decide +kernel
theorem line2falsetrue4 : bill 2 false true (atIndex 4) = page.item gate (Book.denom state) 2 false true (atIndex 4) := by decide +kernel
theorem line2falsetrue5 : bill 2 false true (atIndex 5) = page.item gate (Book.denom state) 2 false true (atIndex 5) := by decide +kernel
theorem line2falsetrue6 : bill 2 false true (atIndex 6) = page.item gate (Book.denom state) 2 false true (atIndex 6) := by decide +kernel
theorem line2falsetrue7 : bill 2 false true (atIndex 7) = page.item gate (Book.denom state) 2 false true (atIndex 7) := by decide +kernel
theorem line2falsetrue8 : bill 2 false true (atIndex 8) = page.item gate (Book.denom state) 2 false true (atIndex 8) := by decide +kernel
theorem line2falsetrue : ∀ y : Ind, bill 2 false true y = page.item gate (Book.denom state) 2 false true y := by
  apply complete (fun y : Ind => bill 2 false true y = page.item gate (Book.denom state) 2 false true y)
  exact ⟨line2falsetrue0,line2falsetrue1,line2falsetrue2,line2falsetrue3,line2falsetrue4,line2falsetrue5,line2falsetrue6,line2falsetrue7,line2falsetrue8,trivial⟩

theorem line2truefalse0 : bill 2 true false (atIndex 0) = page.item gate (Book.denom state) 2 true false (atIndex 0) := by decide +kernel
theorem line2truefalse1 : bill 2 true false (atIndex 1) = page.item gate (Book.denom state) 2 true false (atIndex 1) := by decide +kernel
theorem line2truefalse2 : bill 2 true false (atIndex 2) = page.item gate (Book.denom state) 2 true false (atIndex 2) := by decide +kernel
theorem line2truefalse3 : bill 2 true false (atIndex 3) = page.item gate (Book.denom state) 2 true false (atIndex 3) := by decide +kernel
theorem line2truefalse4 : bill 2 true false (atIndex 4) = page.item gate (Book.denom state) 2 true false (atIndex 4) := by decide +kernel
theorem line2truefalse5 : bill 2 true false (atIndex 5) = page.item gate (Book.denom state) 2 true false (atIndex 5) := by decide +kernel
theorem line2truefalse6 : bill 2 true false (atIndex 6) = page.item gate (Book.denom state) 2 true false (atIndex 6) := by decide +kernel
theorem line2truefalse7 : bill 2 true false (atIndex 7) = page.item gate (Book.denom state) 2 true false (atIndex 7) := by decide +kernel
theorem line2truefalse8 : bill 2 true false (atIndex 8) = page.item gate (Book.denom state) 2 true false (atIndex 8) := by decide +kernel
theorem line2truefalse : ∀ y : Ind, bill 2 true false y = page.item gate (Book.denom state) 2 true false y := by
  apply complete (fun y : Ind => bill 2 true false y = page.item gate (Book.denom state) 2 true false y)
  exact ⟨line2truefalse0,line2truefalse1,line2truefalse2,line2truefalse3,line2truefalse4,line2truefalse5,line2truefalse6,line2truefalse7,line2truefalse8,trivial⟩

theorem line2truetrue0 : bill 2 true true (atIndex 0) = page.item gate (Book.denom state) 2 true true (atIndex 0) := by decide +kernel
theorem line2truetrue1 : bill 2 true true (atIndex 1) = page.item gate (Book.denom state) 2 true true (atIndex 1) := by decide +kernel
theorem line2truetrue2 : bill 2 true true (atIndex 2) = page.item gate (Book.denom state) 2 true true (atIndex 2) := by decide +kernel
theorem line2truetrue3 : bill 2 true true (atIndex 3) = page.item gate (Book.denom state) 2 true true (atIndex 3) := by decide +kernel
theorem line2truetrue4 : bill 2 true true (atIndex 4) = page.item gate (Book.denom state) 2 true true (atIndex 4) := by decide +kernel
theorem line2truetrue5 : bill 2 true true (atIndex 5) = page.item gate (Book.denom state) 2 true true (atIndex 5) := by decide +kernel
theorem line2truetrue6 : bill 2 true true (atIndex 6) = page.item gate (Book.denom state) 2 true true (atIndex 6) := by decide +kernel
theorem line2truetrue7 : bill 2 true true (atIndex 7) = page.item gate (Book.denom state) 2 true true (atIndex 7) := by decide +kernel
theorem line2truetrue8 : bill 2 true true (atIndex 8) = page.item gate (Book.denom state) 2 true true (atIndex 8) := by decide +kernel
theorem line2truetrue : ∀ y : Ind, bill 2 true true y = page.item gate (Book.denom state) 2 true true y := by
  apply complete (fun y : Ind => bill 2 true true y = page.item gate (Book.denom state) 2 true true y)
  exact ⟨line2truetrue0,line2truetrue1,line2truetrue2,line2truetrue3,line2truetrue4,line2truetrue5,line2truetrue6,line2truetrue7,line2truetrue8,trivial⟩

theorem cost2 : ∀ v f s, bill 2 v f s = page.item gate (Book.denom state) 2 v f s :=
  bool_pair (bool_pair line2falsefalse line2falsetrue) (bool_pair line2truefalse line2truetrue)

end Nematic.Quilt.RightBand
