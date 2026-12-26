module

public import Nematic.QuiltQuick
public import Nematic.RightBandData

/-!
# Certified strip tensor, RightBand — Row1
-/

@[expose] public section
noncomputable section

namespace Nematic.Quilt.RightBand
open Crate Crate.Shape

set_option maxHeartbeats 0
set_option maxRecDepth 16384

theorem testRow10 : ((page.across true).column (atIndex 0)).same (Bank.double legs true 120 (atIndex 0)) = true := by decide +kernel
theorem testRow11 : ((page.across true).column (atIndex 1)).same (Bank.double legs true 120 (atIndex 1)) = true := by decide +kernel
theorem testRow12 : ((page.across true).column (atIndex 2)).same (Bank.double legs true 120 (atIndex 2)) = true := by decide +kernel
theorem testRow13 : ((page.across true).column (atIndex 3)).same (Bank.double legs true 120 (atIndex 3)) = true := by decide +kernel
theorem testRow14 : ((page.across true).column (atIndex 4)).same (Bank.double legs true 120 (atIndex 4)) = true := by decide +kernel
theorem testRow15 : ((page.across true).column (atIndex 5)).same (Bank.double legs true 120 (atIndex 5)) = true := by decide +kernel
theorem testRow16 : ((page.across true).column (atIndex 6)).same (Bank.double legs true 120 (atIndex 6)) = true := by decide +kernel
theorem testRow17 : ((page.across true).column (atIndex 7)).same (Bank.double legs true 120 (atIndex 7)) = true := by decide +kernel
theorem testRow18 : ((page.across true).column (atIndex 8)).same (Bank.double legs true 120 (atIndex 8)) = true := by decide +kernel
theorem testRow19 : ((page.across true).column (atIndex 9)).same (Bank.double legs true 120 (atIndex 9)) = true := by decide +kernel
theorem testRow110 : ((page.across true).column (atIndex 10)).same (Bank.double legs true 120 (atIndex 10)) = true := by decide +kernel
theorem testRow111 : ((page.across true).column (atIndex 11)).same (Bank.double legs true 120 (atIndex 11)) = true := by decide +kernel
theorem testRow112 : ((page.across true).column (atIndex 12)).same (Bank.double legs true 120 (atIndex 12)) = true := by decide +kernel
theorem testRow113 : ((page.across true).column (atIndex 13)).same (Bank.double legs true 120 (atIndex 13)) = true := by decide +kernel
theorem testRow114 : ((page.across true).column (atIndex 14)).same (Bank.double legs true 120 (atIndex 14)) = true := by decide +kernel
theorem testRow115 : ((page.across true).column (atIndex 15)).same (Bank.double legs true 120 (atIndex 15)) = true := by decide +kernel
theorem testRow116 : ((page.across true).column (atIndex 16)).same (Bank.double legs true 120 (atIndex 16)) = true := by decide +kernel
theorem testRow117 : ((page.across true).column (atIndex 17)).same (Bank.double legs true 120 (atIndex 17)) = true := by decide +kernel
theorem testRow118 : ((page.across true).column (atIndex 18)).same (Bank.double legs true 120 (atIndex 18)) = true := by decide +kernel
theorem testRow119 : ((page.across true).column (atIndex 19)).same (Bank.double legs true 120 (atIndex 19)) = true := by decide +kernel
theorem testRow120 : ((page.across true).column (atIndex 20)).same (Bank.double legs true 120 (atIndex 20)) = true := by decide +kernel
theorem testRow121 : ((page.across true).column (atIndex 21)).same (Bank.double legs true 120 (atIndex 21)) = true := by decide +kernel
theorem testRow122 : ((page.across true).column (atIndex 22)).same (Bank.double legs true 120 (atIndex 22)) = true := by decide +kernel
theorem testRow123 : ((page.across true).column (atIndex 23)).same (Bank.double legs true 120 (atIndex 23)) = true := by decide +kernel
theorem testRow124 : ((page.across true).column (atIndex 24)).same (Bank.double legs true 120 (atIndex 24)) = true := by decide +kernel
theorem testRow125 : ((page.across true).column (atIndex 25)).same (Bank.double legs true 120 (atIndex 25)) = true := by decide +kernel
theorem testRow126 : ((page.across true).column (atIndex 26)).same (Bank.double legs true 120 (atIndex 26)) = true := by decide +kernel
theorem testRow127 : ((page.across true).column (atIndex 27)).same (Bank.double legs true 120 (atIndex 27)) = true := by decide +kernel
theorem testRow128 : ((page.across true).column (atIndex 28)).same (Bank.double legs true 120 (atIndex 28)) = true := by decide +kernel
theorem testRow129 : ((page.across true).column (atIndex 29)).same (Bank.double legs true 120 (atIndex 29)) = true := by decide +kernel
theorem testRow130 : ((page.across true).column (atIndex 30)).same (Bank.double legs true 120 (atIndex 30)) = true := by decide +kernel
theorem testRow131 : ((page.across true).column (atIndex 31)).same (Bank.double legs true 120 (atIndex 31)) = true := by decide +kernel
theorem testRow132 : ((page.across true).column (atIndex 32)).same (Bank.double legs true 120 (atIndex 32)) = true := by decide +kernel
theorem testRow133 : ((page.across true).column (atIndex 33)).same (Bank.double legs true 120 (atIndex 33)) = true := by decide +kernel
theorem testRow134 : ((page.across true).column (atIndex 34)).same (Bank.double legs true 120 (atIndex 34)) = true := by decide +kernel
theorem testRow135 : ((page.across true).column (atIndex 35)).same (Bank.double legs true 120 (atIndex 35)) = true := by decide +kernel
theorem testRow136 : ((page.across true).column (atIndex 36)).same (Bank.double legs true 120 (atIndex 36)) = true := by decide +kernel
theorem testRow137 : ((page.across true).column (atIndex 37)).same (Bank.double legs true 120 (atIndex 37)) = true := by decide +kernel
theorem testRow138 : ((page.across true).column (atIndex 38)).same (Bank.double legs true 120 (atIndex 38)) = true := by decide +kernel
theorem testRow139 : ((page.across true).column (atIndex 39)).same (Bank.double legs true 120 (atIndex 39)) = true := by decide +kernel
theorem testRow140 : ((page.across true).column (atIndex 40)).same (Bank.double legs true 120 (atIndex 40)) = true := by decide +kernel
theorem testRow141 : ((page.across true).column (atIndex 41)).same (Bank.double legs true 120 (atIndex 41)) = true := by decide +kernel
theorem testRow142 : ((page.across true).column (atIndex 42)).same (Bank.double legs true 120 (atIndex 42)) = true := by decide +kernel
theorem testRow143 : ((page.across true).column (atIndex 43)).same (Bank.double legs true 120 (atIndex 43)) = true := by decide +kernel
theorem testRow144 : ((page.across true).column (atIndex 44)).same (Bank.double legs true 120 (atIndex 44)) = true := by decide +kernel
theorem testRow145 : ((page.across true).column (atIndex 45)).same (Bank.double legs true 120 (atIndex 45)) = true := by decide +kernel
theorem testRow146 : ((page.across true).column (atIndex 46)).same (Bank.double legs true 120 (atIndex 46)) = true := by decide +kernel
theorem testRow147 : ((page.across true).column (atIndex 47)).same (Bank.double legs true 120 (atIndex 47)) = true := by decide +kernel
theorem testRow148 : ((page.across true).column (atIndex 48)).same (Bank.double legs true 120 (atIndex 48)) = true := by decide +kernel
theorem testRow149 : ((page.across true).column (atIndex 49)).same (Bank.double legs true 120 (atIndex 49)) = true := by decide +kernel
theorem testRow150 : ((page.across true).column (atIndex 50)).same (Bank.double legs true 120 (atIndex 50)) = true := by decide +kernel
theorem testRow151 : ((page.across true).column (atIndex 51)).same (Bank.double legs true 120 (atIndex 51)) = true := by decide +kernel
theorem testRow152 : ((page.across true).column (atIndex 52)).same (Bank.double legs true 120 (atIndex 52)) = true := by decide +kernel
theorem testRow153 : ((page.across true).column (atIndex 53)).same (Bank.double legs true 120 (atIndex 53)) = true := by decide +kernel
theorem testRow154 : ((page.across true).column (atIndex 54)).same (Bank.double legs true 120 (atIndex 54)) = true := by decide +kernel
theorem testRow155 : ((page.across true).column (atIndex 55)).same (Bank.double legs true 120 (atIndex 55)) = true := by decide +kernel
theorem testRow156 : ((page.across true).column (atIndex 56)).same (Bank.double legs true 120 (atIndex 56)) = true := by decide +kernel
theorem testRow157 : ((page.across true).column (atIndex 57)).same (Bank.double legs true 120 (atIndex 57)) = true := by decide +kernel
theorem testRow158 : ((page.across true).column (atIndex 58)).same (Bank.double legs true 120 (atIndex 58)) = true := by decide +kernel
theorem testRow159 : ((page.across true).column (atIndex 59)).same (Bank.double legs true 120 (atIndex 59)) = true := by decide +kernel
theorem testRow160 : ((page.across true).column (atIndex 60)).same (Bank.double legs true 120 (atIndex 60)) = true := by decide +kernel
theorem testRow161 : ((page.across true).column (atIndex 61)).same (Bank.double legs true 120 (atIndex 61)) = true := by decide +kernel
theorem testRow162 : ((page.across true).column (atIndex 62)).same (Bank.double legs true 120 (atIndex 62)) = true := by decide +kernel
theorem testRow163 : ((page.across true).column (atIndex 63)).same (Bank.double legs true 120 (atIndex 63)) = true := by decide +kernel
theorem testRow164 : ((page.across true).column (atIndex 64)).same (Bank.double legs true 120 (atIndex 64)) = true := by decide +kernel
theorem testRow165 : ((page.across true).column (atIndex 65)).same (Bank.double legs true 120 (atIndex 65)) = true := by decide +kernel
theorem testRow166 : ((page.across true).column (atIndex 66)).same (Bank.double legs true 120 (atIndex 66)) = true := by decide +kernel
theorem testRow167 : ((page.across true).column (atIndex 67)).same (Bank.double legs true 120 (atIndex 67)) = true := by decide +kernel
theorem testRow168 : ((page.across true).column (atIndex 68)).same (Bank.double legs true 120 (atIndex 68)) = true := by decide +kernel
theorem testRow169 : ((page.across true).column (atIndex 69)).same (Bank.double legs true 120 (atIndex 69)) = true := by decide +kernel
theorem testRow170 : ((page.across true).column (atIndex 70)).same (Bank.double legs true 120 (atIndex 70)) = true := by decide +kernel
theorem testRow171 : ((page.across true).column (atIndex 71)).same (Bank.double legs true 120 (atIndex 71)) = true := by decide +kernel
theorem testRow172 : ((page.across true).column (atIndex 72)).same (Bank.double legs true 120 (atIndex 72)) = true := by decide +kernel
theorem testRow173 : ((page.across true).column (atIndex 73)).same (Bank.double legs true 120 (atIndex 73)) = true := by decide +kernel
theorem testRow174 : ((page.across true).column (atIndex 74)).same (Bank.double legs true 120 (atIndex 74)) = true := by decide +kernel
theorem testRow175 : ((page.across true).column (atIndex 75)).same (Bank.double legs true 120 (atIndex 75)) = true := by decide +kernel
theorem testRow176 : ((page.across true).column (atIndex 76)).same (Bank.double legs true 120 (atIndex 76)) = true := by decide +kernel
theorem testRow177 : ((page.across true).column (atIndex 77)).same (Bank.double legs true 120 (atIndex 77)) = true := by decide +kernel
theorem testRow178 : ((page.across true).column (atIndex 78)).same (Bank.double legs true 120 (atIndex 78)) = true := by decide +kernel
theorem testRow179 : ((page.across true).column (atIndex 79)).same (Bank.double legs true 120 (atIndex 79)) = true := by decide +kernel
theorem testRow180 : ((page.across true).column (atIndex 80)).same (Bank.double legs true 120 (atIndex 80)) = true := by decide +kernel
theorem testRow1 : ∀ y : Slot, ((page.across true).column y).same (Bank.long legs true 120 y) = true := by
  simp_rw [← Bank.double_eq]
  apply complete (fun y : Slot => ((page.across true).column y).same (Bank.double legs true 120 y) = true)
  exact ⟨testRow10,testRow11,testRow12,testRow13,testRow14,testRow15,testRow16,testRow17,testRow18,testRow19,testRow110,testRow111,testRow112,testRow113,testRow114,testRow115,testRow116,testRow117,testRow118,testRow119,testRow120,testRow121,testRow122,testRow123,testRow124,testRow125,testRow126,testRow127,testRow128,testRow129,testRow130,testRow131,testRow132,testRow133,testRow134,testRow135,testRow136,testRow137,testRow138,testRow139,testRow140,testRow141,testRow142,testRow143,testRow144,testRow145,testRow146,testRow147,testRow148,testRow149,testRow150,testRow151,testRow152,testRow153,testRow154,testRow155,testRow156,testRow157,testRow158,testRow159,testRow160,testRow161,testRow162,testRow163,testRow164,testRow165,testRow166,testRow167,testRow168,testRow169,testRow170,testRow171,testRow172,testRow173,testRow174,testRow175,testRow176,testRow177,testRow178,testRow179,testRow180,trivial⟩


end Nematic.Quilt.RightBand
