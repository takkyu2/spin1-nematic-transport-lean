module

public import Nematic.QuiltQuick
public import Nematic.RightBandData

/-!
# Certified strip tensor, RightBand — Body
-/

@[expose] public section
noncomputable section

namespace Nematic.Quilt.RightBand
open Crate Crate.Shape

set_option maxHeartbeats 0
set_option maxRecDepth 16384

theorem testBody0 : (before.column (atIndex 0)).same (state.entries (atIndex 0)) = true := by decide +kernel
theorem testBody1 : (before.column (atIndex 1)).same (state.entries (atIndex 1)) = true := by decide +kernel
theorem testBody2 : (before.column (atIndex 2)).same (state.entries (atIndex 2)) = true := by decide +kernel
theorem testBody3 : (before.column (atIndex 3)).same (state.entries (atIndex 3)) = true := by decide +kernel
theorem testBody4 : (before.column (atIndex 4)).same (state.entries (atIndex 4)) = true := by decide +kernel
theorem testBody5 : (before.column (atIndex 5)).same (state.entries (atIndex 5)) = true := by decide +kernel
theorem testBody6 : (before.column (atIndex 6)).same (state.entries (atIndex 6)) = true := by decide +kernel
theorem testBody7 : (before.column (atIndex 7)).same (state.entries (atIndex 7)) = true := by decide +kernel
theorem testBody8 : (before.column (atIndex 8)).same (state.entries (atIndex 8)) = true := by decide +kernel
theorem testBody9 : (before.column (atIndex 9)).same (state.entries (atIndex 9)) = true := by decide +kernel
theorem testBody10 : (before.column (atIndex 10)).same (state.entries (atIndex 10)) = true := by decide +kernel
theorem testBody11 : (before.column (atIndex 11)).same (state.entries (atIndex 11)) = true := by decide +kernel
theorem testBody12 : (before.column (atIndex 12)).same (state.entries (atIndex 12)) = true := by decide +kernel
theorem testBody13 : (before.column (atIndex 13)).same (state.entries (atIndex 13)) = true := by decide +kernel
theorem testBody14 : (before.column (atIndex 14)).same (state.entries (atIndex 14)) = true := by decide +kernel
theorem testBody15 : (before.column (atIndex 15)).same (state.entries (atIndex 15)) = true := by decide +kernel
theorem testBody16 : (before.column (atIndex 16)).same (state.entries (atIndex 16)) = true := by decide +kernel
theorem testBody17 : (before.column (atIndex 17)).same (state.entries (atIndex 17)) = true := by decide +kernel
theorem testBody18 : (before.column (atIndex 18)).same (state.entries (atIndex 18)) = true := by decide +kernel
theorem testBody19 : (before.column (atIndex 19)).same (state.entries (atIndex 19)) = true := by decide +kernel
theorem testBody20 : (before.column (atIndex 20)).same (state.entries (atIndex 20)) = true := by decide +kernel
theorem testBody21 : (before.column (atIndex 21)).same (state.entries (atIndex 21)) = true := by decide +kernel
theorem testBody22 : (before.column (atIndex 22)).same (state.entries (atIndex 22)) = true := by decide +kernel
theorem testBody23 : (before.column (atIndex 23)).same (state.entries (atIndex 23)) = true := by decide +kernel
theorem testBody24 : (before.column (atIndex 24)).same (state.entries (atIndex 24)) = true := by decide +kernel
theorem testBody25 : (before.column (atIndex 25)).same (state.entries (atIndex 25)) = true := by decide +kernel
theorem testBody26 : (before.column (atIndex 26)).same (state.entries (atIndex 26)) = true := by decide +kernel
theorem testBody27 : (before.column (atIndex 27)).same (state.entries (atIndex 27)) = true := by decide +kernel
theorem testBody28 : (before.column (atIndex 28)).same (state.entries (atIndex 28)) = true := by decide +kernel
theorem testBody29 : (before.column (atIndex 29)).same (state.entries (atIndex 29)) = true := by decide +kernel
theorem testBody30 : (before.column (atIndex 30)).same (state.entries (atIndex 30)) = true := by decide +kernel
theorem testBody31 : (before.column (atIndex 31)).same (state.entries (atIndex 31)) = true := by decide +kernel
theorem testBody32 : (before.column (atIndex 32)).same (state.entries (atIndex 32)) = true := by decide +kernel
theorem testBody33 : (before.column (atIndex 33)).same (state.entries (atIndex 33)) = true := by decide +kernel
theorem testBody34 : (before.column (atIndex 34)).same (state.entries (atIndex 34)) = true := by decide +kernel
theorem testBody35 : (before.column (atIndex 35)).same (state.entries (atIndex 35)) = true := by decide +kernel
theorem testBody36 : (before.column (atIndex 36)).same (state.entries (atIndex 36)) = true := by decide +kernel
theorem testBody37 : (before.column (atIndex 37)).same (state.entries (atIndex 37)) = true := by decide +kernel
theorem testBody38 : (before.column (atIndex 38)).same (state.entries (atIndex 38)) = true := by decide +kernel
theorem testBody39 : (before.column (atIndex 39)).same (state.entries (atIndex 39)) = true := by decide +kernel
theorem testBody40 : (before.column (atIndex 40)).same (state.entries (atIndex 40)) = true := by decide +kernel
theorem testBody41 : (before.column (atIndex 41)).same (state.entries (atIndex 41)) = true := by decide +kernel
theorem testBody42 : (before.column (atIndex 42)).same (state.entries (atIndex 42)) = true := by decide +kernel
theorem testBody43 : (before.column (atIndex 43)).same (state.entries (atIndex 43)) = true := by decide +kernel
theorem testBody44 : (before.column (atIndex 44)).same (state.entries (atIndex 44)) = true := by decide +kernel
theorem testBody45 : (before.column (atIndex 45)).same (state.entries (atIndex 45)) = true := by decide +kernel
theorem testBody46 : (before.column (atIndex 46)).same (state.entries (atIndex 46)) = true := by decide +kernel
theorem testBody47 : (before.column (atIndex 47)).same (state.entries (atIndex 47)) = true := by decide +kernel
theorem testBody48 : (before.column (atIndex 48)).same (state.entries (atIndex 48)) = true := by decide +kernel
theorem testBody49 : (before.column (atIndex 49)).same (state.entries (atIndex 49)) = true := by decide +kernel
theorem testBody50 : (before.column (atIndex 50)).same (state.entries (atIndex 50)) = true := by decide +kernel
theorem testBody51 : (before.column (atIndex 51)).same (state.entries (atIndex 51)) = true := by decide +kernel
theorem testBody52 : (before.column (atIndex 52)).same (state.entries (atIndex 52)) = true := by decide +kernel
theorem testBody53 : (before.column (atIndex 53)).same (state.entries (atIndex 53)) = true := by decide +kernel
theorem testBody54 : (before.column (atIndex 54)).same (state.entries (atIndex 54)) = true := by decide +kernel
theorem testBody55 : (before.column (atIndex 55)).same (state.entries (atIndex 55)) = true := by decide +kernel
theorem testBody56 : (before.column (atIndex 56)).same (state.entries (atIndex 56)) = true := by decide +kernel
theorem testBody57 : (before.column (atIndex 57)).same (state.entries (atIndex 57)) = true := by decide +kernel
theorem testBody58 : (before.column (atIndex 58)).same (state.entries (atIndex 58)) = true := by decide +kernel
theorem testBody59 : (before.column (atIndex 59)).same (state.entries (atIndex 59)) = true := by decide +kernel
theorem testBody60 : (before.column (atIndex 60)).same (state.entries (atIndex 60)) = true := by decide +kernel
theorem testBody61 : (before.column (atIndex 61)).same (state.entries (atIndex 61)) = true := by decide +kernel
theorem testBody62 : (before.column (atIndex 62)).same (state.entries (atIndex 62)) = true := by decide +kernel
theorem testBody63 : (before.column (atIndex 63)).same (state.entries (atIndex 63)) = true := by decide +kernel
theorem testBody64 : (before.column (atIndex 64)).same (state.entries (atIndex 64)) = true := by decide +kernel
theorem testBody65 : (before.column (atIndex 65)).same (state.entries (atIndex 65)) = true := by decide +kernel
theorem testBody66 : (before.column (atIndex 66)).same (state.entries (atIndex 66)) = true := by decide +kernel
theorem testBody67 : (before.column (atIndex 67)).same (state.entries (atIndex 67)) = true := by decide +kernel
theorem testBody68 : (before.column (atIndex 68)).same (state.entries (atIndex 68)) = true := by decide +kernel
theorem testBody69 : (before.column (atIndex 69)).same (state.entries (atIndex 69)) = true := by decide +kernel
theorem testBody70 : (before.column (atIndex 70)).same (state.entries (atIndex 70)) = true := by decide +kernel
theorem testBody71 : (before.column (atIndex 71)).same (state.entries (atIndex 71)) = true := by decide +kernel
theorem testBody72 : (before.column (atIndex 72)).same (state.entries (atIndex 72)) = true := by decide +kernel
theorem testBody73 : (before.column (atIndex 73)).same (state.entries (atIndex 73)) = true := by decide +kernel
theorem testBody74 : (before.column (atIndex 74)).same (state.entries (atIndex 74)) = true := by decide +kernel
theorem testBody75 : (before.column (atIndex 75)).same (state.entries (atIndex 75)) = true := by decide +kernel
theorem testBody76 : (before.column (atIndex 76)).same (state.entries (atIndex 76)) = true := by decide +kernel
theorem testBody77 : (before.column (atIndex 77)).same (state.entries (atIndex 77)) = true := by decide +kernel
theorem testBody78 : (before.column (atIndex 78)).same (state.entries (atIndex 78)) = true := by decide +kernel
theorem testBody79 : (before.column (atIndex 79)).same (state.entries (atIndex 79)) = true := by decide +kernel
theorem testBody80 : (before.column (atIndex 80)).same (state.entries (atIndex 80)) = true := by decide +kernel
theorem testBody : ∀ y : Slot, (before.column y).same (state.face y) = true := by
  simp_rw [← Bank.entries_eq]
  apply complete (fun y : Slot => (before.column y).same (state.entries y) = true)
  exact ⟨testBody0,testBody1,testBody2,testBody3,testBody4,testBody5,testBody6,testBody7,testBody8,testBody9,testBody10,testBody11,testBody12,testBody13,testBody14,testBody15,testBody16,testBody17,testBody18,testBody19,testBody20,testBody21,testBody22,testBody23,testBody24,testBody25,testBody26,testBody27,testBody28,testBody29,testBody30,testBody31,testBody32,testBody33,testBody34,testBody35,testBody36,testBody37,testBody38,testBody39,testBody40,testBody41,testBody42,testBody43,testBody44,testBody45,testBody46,testBody47,testBody48,testBody49,testBody50,testBody51,testBody52,testBody53,testBody54,testBody55,testBody56,testBody57,testBody58,testBody59,testBody60,testBody61,testBody62,testBody63,testBody64,testBody65,testBody66,testBody67,testBody68,testBody69,testBody70,testBody71,testBody72,testBody73,testBody74,testBody75,testBody76,testBody77,testBody78,testBody79,testBody80,trivial⟩


end Nematic.Quilt.RightBand
