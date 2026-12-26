module

public import Nematic.RightBandData

/-!
# Certified strip tensor, RightBand — Step3
-/

@[expose] public section
noncomputable section

namespace Nematic.Quilt.RightBand
open Crate Crate.Shape

set_option maxHeartbeats 0
set_option maxRecDepth 16384

theorem line3falsefalse0 : bill 3 false false (atIndex 0) = page.item gate (Book.denom state) 3 false false (atIndex 0) := by decide +kernel
theorem line3falsefalse1 : bill 3 false false (atIndex 1) = page.item gate (Book.denom state) 3 false false (atIndex 1) := by decide +kernel
theorem line3falsefalse2 : bill 3 false false (atIndex 2) = page.item gate (Book.denom state) 3 false false (atIndex 2) := by decide +kernel
theorem line3falsefalse3 : bill 3 false false (atIndex 3) = page.item gate (Book.denom state) 3 false false (atIndex 3) := by decide +kernel
theorem line3falsefalse4 : bill 3 false false (atIndex 4) = page.item gate (Book.denom state) 3 false false (atIndex 4) := by decide +kernel
theorem line3falsefalse5 : bill 3 false false (atIndex 5) = page.item gate (Book.denom state) 3 false false (atIndex 5) := by decide +kernel
theorem line3falsefalse6 : bill 3 false false (atIndex 6) = page.item gate (Book.denom state) 3 false false (atIndex 6) := by decide +kernel
theorem line3falsefalse7 : bill 3 false false (atIndex 7) = page.item gate (Book.denom state) 3 false false (atIndex 7) := by decide +kernel
theorem line3falsefalse8 : bill 3 false false (atIndex 8) = page.item gate (Book.denom state) 3 false false (atIndex 8) := by decide +kernel
theorem line3falsefalse : ∀ y : Ind, bill 3 false false y = page.item gate (Book.denom state) 3 false false y := by
  apply complete (fun y : Ind => bill 3 false false y = page.item gate (Book.denom state) 3 false false y)
  exact ⟨line3falsefalse0,line3falsefalse1,line3falsefalse2,line3falsefalse3,line3falsefalse4,line3falsefalse5,line3falsefalse6,line3falsefalse7,line3falsefalse8,trivial⟩

theorem line3falsetrue0 : bill 3 false true (atIndex 0) = page.item gate (Book.denom state) 3 false true (atIndex 0) := by decide +kernel
theorem line3falsetrue1 : bill 3 false true (atIndex 1) = page.item gate (Book.denom state) 3 false true (atIndex 1) := by decide +kernel
theorem line3falsetrue2 : bill 3 false true (atIndex 2) = page.item gate (Book.denom state) 3 false true (atIndex 2) := by decide +kernel
theorem line3falsetrue3 : bill 3 false true (atIndex 3) = page.item gate (Book.denom state) 3 false true (atIndex 3) := by decide +kernel
theorem line3falsetrue4 : bill 3 false true (atIndex 4) = page.item gate (Book.denom state) 3 false true (atIndex 4) := by decide +kernel
theorem line3falsetrue5 : bill 3 false true (atIndex 5) = page.item gate (Book.denom state) 3 false true (atIndex 5) := by decide +kernel
theorem line3falsetrue6 : bill 3 false true (atIndex 6) = page.item gate (Book.denom state) 3 false true (atIndex 6) := by decide +kernel
theorem line3falsetrue7 : bill 3 false true (atIndex 7) = page.item gate (Book.denom state) 3 false true (atIndex 7) := by decide +kernel
theorem line3falsetrue8 : bill 3 false true (atIndex 8) = page.item gate (Book.denom state) 3 false true (atIndex 8) := by decide +kernel
theorem line3falsetrue : ∀ y : Ind, bill 3 false true y = page.item gate (Book.denom state) 3 false true y := by
  apply complete (fun y : Ind => bill 3 false true y = page.item gate (Book.denom state) 3 false true y)
  exact ⟨line3falsetrue0,line3falsetrue1,line3falsetrue2,line3falsetrue3,line3falsetrue4,line3falsetrue5,line3falsetrue6,line3falsetrue7,line3falsetrue8,trivial⟩

theorem line3truefalse0 : bill 3 true false (atIndex 0) = page.item gate (Book.denom state) 3 true false (atIndex 0) := by decide +kernel
theorem line3truefalse1 : bill 3 true false (atIndex 1) = page.item gate (Book.denom state) 3 true false (atIndex 1) := by decide +kernel
theorem line3truefalse2 : bill 3 true false (atIndex 2) = page.item gate (Book.denom state) 3 true false (atIndex 2) := by decide +kernel
theorem line3truefalse3 : bill 3 true false (atIndex 3) = page.item gate (Book.denom state) 3 true false (atIndex 3) := by decide +kernel
theorem line3truefalse4 : bill 3 true false (atIndex 4) = page.item gate (Book.denom state) 3 true false (atIndex 4) := by decide +kernel
theorem line3truefalse5 : bill 3 true false (atIndex 5) = page.item gate (Book.denom state) 3 true false (atIndex 5) := by decide +kernel
theorem line3truefalse6 : bill 3 true false (atIndex 6) = page.item gate (Book.denom state) 3 true false (atIndex 6) := by decide +kernel
theorem line3truefalse7 : bill 3 true false (atIndex 7) = page.item gate (Book.denom state) 3 true false (atIndex 7) := by decide +kernel
theorem line3truefalse8 : bill 3 true false (atIndex 8) = page.item gate (Book.denom state) 3 true false (atIndex 8) := by decide +kernel
theorem line3truefalse : ∀ y : Ind, bill 3 true false y = page.item gate (Book.denom state) 3 true false y := by
  apply complete (fun y : Ind => bill 3 true false y = page.item gate (Book.denom state) 3 true false y)
  exact ⟨line3truefalse0,line3truefalse1,line3truefalse2,line3truefalse3,line3truefalse4,line3truefalse5,line3truefalse6,line3truefalse7,line3truefalse8,trivial⟩

theorem line3truetrue0 : bill 3 true true (atIndex 0) = page.item gate (Book.denom state) 3 true true (atIndex 0) := by decide +kernel
theorem line3truetrue1 : bill 3 true true (atIndex 1) = page.item gate (Book.denom state) 3 true true (atIndex 1) := by decide +kernel
theorem line3truetrue2 : bill 3 true true (atIndex 2) = page.item gate (Book.denom state) 3 true true (atIndex 2) := by decide +kernel
theorem line3truetrue3 : bill 3 true true (atIndex 3) = page.item gate (Book.denom state) 3 true true (atIndex 3) := by decide +kernel
theorem line3truetrue4 : bill 3 true true (atIndex 4) = page.item gate (Book.denom state) 3 true true (atIndex 4) := by decide +kernel
theorem line3truetrue5 : bill 3 true true (atIndex 5) = page.item gate (Book.denom state) 3 true true (atIndex 5) := by decide +kernel
theorem line3truetrue6 : bill 3 true true (atIndex 6) = page.item gate (Book.denom state) 3 true true (atIndex 6) := by decide +kernel
theorem line3truetrue7 : bill 3 true true (atIndex 7) = page.item gate (Book.denom state) 3 true true (atIndex 7) := by decide +kernel
theorem line3truetrue8 : bill 3 true true (atIndex 8) = page.item gate (Book.denom state) 3 true true (atIndex 8) := by decide +kernel
theorem line3truetrue : ∀ y : Ind, bill 3 true true y = page.item gate (Book.denom state) 3 true true y := by
  apply complete (fun y : Ind => bill 3 true true y = page.item gate (Book.denom state) 3 true true y)
  exact ⟨line3truetrue0,line3truetrue1,line3truetrue2,line3truetrue3,line3truetrue4,line3truetrue5,line3truetrue6,line3truetrue7,line3truetrue8,trivial⟩

theorem cost3 : ∀ v f s, bill 3 v f s = page.item gate (Book.denom state) 3 v f s :=
  bool_pair (bool_pair line3falsefalse line3falsetrue) (bool_pair line3truefalse line3truetrue)

end Nematic.Quilt.RightBand
