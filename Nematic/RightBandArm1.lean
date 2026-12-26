module

public import Nematic.QuiltQuick
public import Nematic.RightBandData

/-!
# Certified strip tensor, RightBand — Arm1
-/

@[expose] public section
noncomputable section

namespace Nematic.Quilt.RightBand
open Crate Crate.Shape

set_option maxHeartbeats 0
set_option maxRecDepth 16384

theorem testArm10 : (legs true (atIndex 0)).same (state.halfRow true (atIndex 0)) = true := by decide +kernel
theorem testArm11 : (legs true (atIndex 1)).same (state.halfRow true (atIndex 1)) = true := by decide +kernel
theorem testArm12 : (legs true (atIndex 2)).same (state.halfRow true (atIndex 2)) = true := by decide +kernel
theorem testArm13 : (legs true (atIndex 3)).same (state.halfRow true (atIndex 3)) = true := by decide +kernel
theorem testArm14 : (legs true (atIndex 4)).same (state.halfRow true (atIndex 4)) = true := by decide +kernel
theorem testArm15 : (legs true (atIndex 5)).same (state.halfRow true (atIndex 5)) = true := by decide +kernel
theorem testArm16 : (legs true (atIndex 6)).same (state.halfRow true (atIndex 6)) = true := by decide +kernel
theorem testArm17 : (legs true (atIndex 7)).same (state.halfRow true (atIndex 7)) = true := by decide +kernel
theorem testArm18 : (legs true (atIndex 8)).same (state.halfRow true (atIndex 8)) = true := by decide +kernel
theorem testArm19 : (legs true (atIndex 9)).same (state.halfRow true (atIndex 9)) = true := by decide +kernel
theorem testArm110 : (legs true (atIndex 10)).same (state.halfRow true (atIndex 10)) = true := by decide +kernel
theorem testArm111 : (legs true (atIndex 11)).same (state.halfRow true (atIndex 11)) = true := by decide +kernel
theorem testArm112 : (legs true (atIndex 12)).same (state.halfRow true (atIndex 12)) = true := by decide +kernel
theorem testArm113 : (legs true (atIndex 13)).same (state.halfRow true (atIndex 13)) = true := by decide +kernel
theorem testArm114 : (legs true (atIndex 14)).same (state.halfRow true (atIndex 14)) = true := by decide +kernel
theorem testArm115 : (legs true (atIndex 15)).same (state.halfRow true (atIndex 15)) = true := by decide +kernel
theorem testArm116 : (legs true (atIndex 16)).same (state.halfRow true (atIndex 16)) = true := by decide +kernel
theorem testArm117 : (legs true (atIndex 17)).same (state.halfRow true (atIndex 17)) = true := by decide +kernel
theorem testArm118 : (legs true (atIndex 18)).same (state.halfRow true (atIndex 18)) = true := by decide +kernel
theorem testArm119 : (legs true (atIndex 19)).same (state.halfRow true (atIndex 19)) = true := by decide +kernel
theorem testArm120 : (legs true (atIndex 20)).same (state.halfRow true (atIndex 20)) = true := by decide +kernel
theorem testArm121 : (legs true (atIndex 21)).same (state.halfRow true (atIndex 21)) = true := by decide +kernel
theorem testArm122 : (legs true (atIndex 22)).same (state.halfRow true (atIndex 22)) = true := by decide +kernel
theorem testArm123 : (legs true (atIndex 23)).same (state.halfRow true (atIndex 23)) = true := by decide +kernel
theorem testArm124 : (legs true (atIndex 24)).same (state.halfRow true (atIndex 24)) = true := by decide +kernel
theorem testArm125 : (legs true (atIndex 25)).same (state.halfRow true (atIndex 25)) = true := by decide +kernel
theorem testArm126 : (legs true (atIndex 26)).same (state.halfRow true (atIndex 26)) = true := by decide +kernel
theorem testArm127 : (legs true (atIndex 27)).same (state.halfRow true (atIndex 27)) = true := by decide +kernel
theorem testArm128 : (legs true (atIndex 28)).same (state.halfRow true (atIndex 28)) = true := by decide +kernel
theorem testArm129 : (legs true (atIndex 29)).same (state.halfRow true (atIndex 29)) = true := by decide +kernel
theorem testArm130 : (legs true (atIndex 30)).same (state.halfRow true (atIndex 30)) = true := by decide +kernel
theorem testArm131 : (legs true (atIndex 31)).same (state.halfRow true (atIndex 31)) = true := by decide +kernel
theorem testArm132 : (legs true (atIndex 32)).same (state.halfRow true (atIndex 32)) = true := by decide +kernel
theorem testArm133 : (legs true (atIndex 33)).same (state.halfRow true (atIndex 33)) = true := by decide +kernel
theorem testArm134 : (legs true (atIndex 34)).same (state.halfRow true (atIndex 34)) = true := by decide +kernel
theorem testArm135 : (legs true (atIndex 35)).same (state.halfRow true (atIndex 35)) = true := by decide +kernel
theorem testArm136 : (legs true (atIndex 36)).same (state.halfRow true (atIndex 36)) = true := by decide +kernel
theorem testArm137 : (legs true (atIndex 37)).same (state.halfRow true (atIndex 37)) = true := by decide +kernel
theorem testArm138 : (legs true (atIndex 38)).same (state.halfRow true (atIndex 38)) = true := by decide +kernel
theorem testArm139 : (legs true (atIndex 39)).same (state.halfRow true (atIndex 39)) = true := by decide +kernel
theorem testArm140 : (legs true (atIndex 40)).same (state.halfRow true (atIndex 40)) = true := by decide +kernel
theorem testArm141 : (legs true (atIndex 41)).same (state.halfRow true (atIndex 41)) = true := by decide +kernel
theorem testArm142 : (legs true (atIndex 42)).same (state.halfRow true (atIndex 42)) = true := by decide +kernel
theorem testArm143 : (legs true (atIndex 43)).same (state.halfRow true (atIndex 43)) = true := by decide +kernel
theorem testArm144 : (legs true (atIndex 44)).same (state.halfRow true (atIndex 44)) = true := by decide +kernel
theorem testArm145 : (legs true (atIndex 45)).same (state.halfRow true (atIndex 45)) = true := by decide +kernel
theorem testArm146 : (legs true (atIndex 46)).same (state.halfRow true (atIndex 46)) = true := by decide +kernel
theorem testArm147 : (legs true (atIndex 47)).same (state.halfRow true (atIndex 47)) = true := by decide +kernel
theorem testArm148 : (legs true (atIndex 48)).same (state.halfRow true (atIndex 48)) = true := by decide +kernel
theorem testArm149 : (legs true (atIndex 49)).same (state.halfRow true (atIndex 49)) = true := by decide +kernel
theorem testArm150 : (legs true (atIndex 50)).same (state.halfRow true (atIndex 50)) = true := by decide +kernel
theorem testArm151 : (legs true (atIndex 51)).same (state.halfRow true (atIndex 51)) = true := by decide +kernel
theorem testArm152 : (legs true (atIndex 52)).same (state.halfRow true (atIndex 52)) = true := by decide +kernel
theorem testArm153 : (legs true (atIndex 53)).same (state.halfRow true (atIndex 53)) = true := by decide +kernel
theorem testArm154 : (legs true (atIndex 54)).same (state.halfRow true (atIndex 54)) = true := by decide +kernel
theorem testArm155 : (legs true (atIndex 55)).same (state.halfRow true (atIndex 55)) = true := by decide +kernel
theorem testArm156 : (legs true (atIndex 56)).same (state.halfRow true (atIndex 56)) = true := by decide +kernel
theorem testArm157 : (legs true (atIndex 57)).same (state.halfRow true (atIndex 57)) = true := by decide +kernel
theorem testArm158 : (legs true (atIndex 58)).same (state.halfRow true (atIndex 58)) = true := by decide +kernel
theorem testArm159 : (legs true (atIndex 59)).same (state.halfRow true (atIndex 59)) = true := by decide +kernel
theorem testArm160 : (legs true (atIndex 60)).same (state.halfRow true (atIndex 60)) = true := by decide +kernel
theorem testArm161 : (legs true (atIndex 61)).same (state.halfRow true (atIndex 61)) = true := by decide +kernel
theorem testArm162 : (legs true (atIndex 62)).same (state.halfRow true (atIndex 62)) = true := by decide +kernel
theorem testArm163 : (legs true (atIndex 63)).same (state.halfRow true (atIndex 63)) = true := by decide +kernel
theorem testArm164 : (legs true (atIndex 64)).same (state.halfRow true (atIndex 64)) = true := by decide +kernel
theorem testArm165 : (legs true (atIndex 65)).same (state.halfRow true (atIndex 65)) = true := by decide +kernel
theorem testArm166 : (legs true (atIndex 66)).same (state.halfRow true (atIndex 66)) = true := by decide +kernel
theorem testArm167 : (legs true (atIndex 67)).same (state.halfRow true (atIndex 67)) = true := by decide +kernel
theorem testArm168 : (legs true (atIndex 68)).same (state.halfRow true (atIndex 68)) = true := by decide +kernel
theorem testArm169 : (legs true (atIndex 69)).same (state.halfRow true (atIndex 69)) = true := by decide +kernel
theorem testArm170 : (legs true (atIndex 70)).same (state.halfRow true (atIndex 70)) = true := by decide +kernel
theorem testArm171 : (legs true (atIndex 71)).same (state.halfRow true (atIndex 71)) = true := by decide +kernel
theorem testArm172 : (legs true (atIndex 72)).same (state.halfRow true (atIndex 72)) = true := by decide +kernel
theorem testArm173 : (legs true (atIndex 73)).same (state.halfRow true (atIndex 73)) = true := by decide +kernel
theorem testArm174 : (legs true (atIndex 74)).same (state.halfRow true (atIndex 74)) = true := by decide +kernel
theorem testArm175 : (legs true (atIndex 75)).same (state.halfRow true (atIndex 75)) = true := by decide +kernel
theorem testArm176 : (legs true (atIndex 76)).same (state.halfRow true (atIndex 76)) = true := by decide +kernel
theorem testArm177 : (legs true (atIndex 77)).same (state.halfRow true (atIndex 77)) = true := by decide +kernel
theorem testArm178 : (legs true (atIndex 78)).same (state.halfRow true (atIndex 78)) = true := by decide +kernel
theorem testArm179 : (legs true (atIndex 79)).same (state.halfRow true (atIndex 79)) = true := by decide +kernel
theorem testArm180 : (legs true (atIndex 80)).same (state.halfRow true (atIndex 80)) = true := by decide +kernel
theorem testArm1 : ∀ y : Slot, (legs true y).same (state.block true y) = true := by
  simp_rw [← Bank.halfRow_eq]
  apply complete (fun y : Slot => (legs true y).same (state.halfRow true y) = true)
  exact ⟨testArm10,testArm11,testArm12,testArm13,testArm14,testArm15,testArm16,testArm17,testArm18,testArm19,testArm110,testArm111,testArm112,testArm113,testArm114,testArm115,testArm116,testArm117,testArm118,testArm119,testArm120,testArm121,testArm122,testArm123,testArm124,testArm125,testArm126,testArm127,testArm128,testArm129,testArm130,testArm131,testArm132,testArm133,testArm134,testArm135,testArm136,testArm137,testArm138,testArm139,testArm140,testArm141,testArm142,testArm143,testArm144,testArm145,testArm146,testArm147,testArm148,testArm149,testArm150,testArm151,testArm152,testArm153,testArm154,testArm155,testArm156,testArm157,testArm158,testArm159,testArm160,testArm161,testArm162,testArm163,testArm164,testArm165,testArm166,testArm167,testArm168,testArm169,testArm170,testArm171,testArm172,testArm173,testArm174,testArm175,testArm176,testArm177,testArm178,testArm179,testArm180,trivial⟩


end Nematic.Quilt.RightBand
