module

public import Nematic.QuiltQuick
public import Nematic.RightBandData

/-!
# Certified strip tensor, RightBand — Arm0
-/

@[expose] public section
noncomputable section

namespace Nematic.Quilt.RightBand
open Crate Crate.Shape

set_option maxHeartbeats 0
set_option maxRecDepth 16384

theorem testArm00 : (legs false (atIndex 0)).same (state.halfRow false (atIndex 0)) = true := by decide +kernel
theorem testArm01 : (legs false (atIndex 1)).same (state.halfRow false (atIndex 1)) = true := by decide +kernel
theorem testArm02 : (legs false (atIndex 2)).same (state.halfRow false (atIndex 2)) = true := by decide +kernel
theorem testArm03 : (legs false (atIndex 3)).same (state.halfRow false (atIndex 3)) = true := by decide +kernel
theorem testArm04 : (legs false (atIndex 4)).same (state.halfRow false (atIndex 4)) = true := by decide +kernel
theorem testArm05 : (legs false (atIndex 5)).same (state.halfRow false (atIndex 5)) = true := by decide +kernel
theorem testArm06 : (legs false (atIndex 6)).same (state.halfRow false (atIndex 6)) = true := by decide +kernel
theorem testArm07 : (legs false (atIndex 7)).same (state.halfRow false (atIndex 7)) = true := by decide +kernel
theorem testArm08 : (legs false (atIndex 8)).same (state.halfRow false (atIndex 8)) = true := by decide +kernel
theorem testArm09 : (legs false (atIndex 9)).same (state.halfRow false (atIndex 9)) = true := by decide +kernel
theorem testArm010 : (legs false (atIndex 10)).same (state.halfRow false (atIndex 10)) = true := by decide +kernel
theorem testArm011 : (legs false (atIndex 11)).same (state.halfRow false (atIndex 11)) = true := by decide +kernel
theorem testArm012 : (legs false (atIndex 12)).same (state.halfRow false (atIndex 12)) = true := by decide +kernel
theorem testArm013 : (legs false (atIndex 13)).same (state.halfRow false (atIndex 13)) = true := by decide +kernel
theorem testArm014 : (legs false (atIndex 14)).same (state.halfRow false (atIndex 14)) = true := by decide +kernel
theorem testArm015 : (legs false (atIndex 15)).same (state.halfRow false (atIndex 15)) = true := by decide +kernel
theorem testArm016 : (legs false (atIndex 16)).same (state.halfRow false (atIndex 16)) = true := by decide +kernel
theorem testArm017 : (legs false (atIndex 17)).same (state.halfRow false (atIndex 17)) = true := by decide +kernel
theorem testArm018 : (legs false (atIndex 18)).same (state.halfRow false (atIndex 18)) = true := by decide +kernel
theorem testArm019 : (legs false (atIndex 19)).same (state.halfRow false (atIndex 19)) = true := by decide +kernel
theorem testArm020 : (legs false (atIndex 20)).same (state.halfRow false (atIndex 20)) = true := by decide +kernel
theorem testArm021 : (legs false (atIndex 21)).same (state.halfRow false (atIndex 21)) = true := by decide +kernel
theorem testArm022 : (legs false (atIndex 22)).same (state.halfRow false (atIndex 22)) = true := by decide +kernel
theorem testArm023 : (legs false (atIndex 23)).same (state.halfRow false (atIndex 23)) = true := by decide +kernel
theorem testArm024 : (legs false (atIndex 24)).same (state.halfRow false (atIndex 24)) = true := by decide +kernel
theorem testArm025 : (legs false (atIndex 25)).same (state.halfRow false (atIndex 25)) = true := by decide +kernel
theorem testArm026 : (legs false (atIndex 26)).same (state.halfRow false (atIndex 26)) = true := by decide +kernel
theorem testArm027 : (legs false (atIndex 27)).same (state.halfRow false (atIndex 27)) = true := by decide +kernel
theorem testArm028 : (legs false (atIndex 28)).same (state.halfRow false (atIndex 28)) = true := by decide +kernel
theorem testArm029 : (legs false (atIndex 29)).same (state.halfRow false (atIndex 29)) = true := by decide +kernel
theorem testArm030 : (legs false (atIndex 30)).same (state.halfRow false (atIndex 30)) = true := by decide +kernel
theorem testArm031 : (legs false (atIndex 31)).same (state.halfRow false (atIndex 31)) = true := by decide +kernel
theorem testArm032 : (legs false (atIndex 32)).same (state.halfRow false (atIndex 32)) = true := by decide +kernel
theorem testArm033 : (legs false (atIndex 33)).same (state.halfRow false (atIndex 33)) = true := by decide +kernel
theorem testArm034 : (legs false (atIndex 34)).same (state.halfRow false (atIndex 34)) = true := by decide +kernel
theorem testArm035 : (legs false (atIndex 35)).same (state.halfRow false (atIndex 35)) = true := by decide +kernel
theorem testArm036 : (legs false (atIndex 36)).same (state.halfRow false (atIndex 36)) = true := by decide +kernel
theorem testArm037 : (legs false (atIndex 37)).same (state.halfRow false (atIndex 37)) = true := by decide +kernel
theorem testArm038 : (legs false (atIndex 38)).same (state.halfRow false (atIndex 38)) = true := by decide +kernel
theorem testArm039 : (legs false (atIndex 39)).same (state.halfRow false (atIndex 39)) = true := by decide +kernel
theorem testArm040 : (legs false (atIndex 40)).same (state.halfRow false (atIndex 40)) = true := by decide +kernel
theorem testArm041 : (legs false (atIndex 41)).same (state.halfRow false (atIndex 41)) = true := by decide +kernel
theorem testArm042 : (legs false (atIndex 42)).same (state.halfRow false (atIndex 42)) = true := by decide +kernel
theorem testArm043 : (legs false (atIndex 43)).same (state.halfRow false (atIndex 43)) = true := by decide +kernel
theorem testArm044 : (legs false (atIndex 44)).same (state.halfRow false (atIndex 44)) = true := by decide +kernel
theorem testArm045 : (legs false (atIndex 45)).same (state.halfRow false (atIndex 45)) = true := by decide +kernel
theorem testArm046 : (legs false (atIndex 46)).same (state.halfRow false (atIndex 46)) = true := by decide +kernel
theorem testArm047 : (legs false (atIndex 47)).same (state.halfRow false (atIndex 47)) = true := by decide +kernel
theorem testArm048 : (legs false (atIndex 48)).same (state.halfRow false (atIndex 48)) = true := by decide +kernel
theorem testArm049 : (legs false (atIndex 49)).same (state.halfRow false (atIndex 49)) = true := by decide +kernel
theorem testArm050 : (legs false (atIndex 50)).same (state.halfRow false (atIndex 50)) = true := by decide +kernel
theorem testArm051 : (legs false (atIndex 51)).same (state.halfRow false (atIndex 51)) = true := by decide +kernel
theorem testArm052 : (legs false (atIndex 52)).same (state.halfRow false (atIndex 52)) = true := by decide +kernel
theorem testArm053 : (legs false (atIndex 53)).same (state.halfRow false (atIndex 53)) = true := by decide +kernel
theorem testArm054 : (legs false (atIndex 54)).same (state.halfRow false (atIndex 54)) = true := by decide +kernel
theorem testArm055 : (legs false (atIndex 55)).same (state.halfRow false (atIndex 55)) = true := by decide +kernel
theorem testArm056 : (legs false (atIndex 56)).same (state.halfRow false (atIndex 56)) = true := by decide +kernel
theorem testArm057 : (legs false (atIndex 57)).same (state.halfRow false (atIndex 57)) = true := by decide +kernel
theorem testArm058 : (legs false (atIndex 58)).same (state.halfRow false (atIndex 58)) = true := by decide +kernel
theorem testArm059 : (legs false (atIndex 59)).same (state.halfRow false (atIndex 59)) = true := by decide +kernel
theorem testArm060 : (legs false (atIndex 60)).same (state.halfRow false (atIndex 60)) = true := by decide +kernel
theorem testArm061 : (legs false (atIndex 61)).same (state.halfRow false (atIndex 61)) = true := by decide +kernel
theorem testArm062 : (legs false (atIndex 62)).same (state.halfRow false (atIndex 62)) = true := by decide +kernel
theorem testArm063 : (legs false (atIndex 63)).same (state.halfRow false (atIndex 63)) = true := by decide +kernel
theorem testArm064 : (legs false (atIndex 64)).same (state.halfRow false (atIndex 64)) = true := by decide +kernel
theorem testArm065 : (legs false (atIndex 65)).same (state.halfRow false (atIndex 65)) = true := by decide +kernel
theorem testArm066 : (legs false (atIndex 66)).same (state.halfRow false (atIndex 66)) = true := by decide +kernel
theorem testArm067 : (legs false (atIndex 67)).same (state.halfRow false (atIndex 67)) = true := by decide +kernel
theorem testArm068 : (legs false (atIndex 68)).same (state.halfRow false (atIndex 68)) = true := by decide +kernel
theorem testArm069 : (legs false (atIndex 69)).same (state.halfRow false (atIndex 69)) = true := by decide +kernel
theorem testArm070 : (legs false (atIndex 70)).same (state.halfRow false (atIndex 70)) = true := by decide +kernel
theorem testArm071 : (legs false (atIndex 71)).same (state.halfRow false (atIndex 71)) = true := by decide +kernel
theorem testArm072 : (legs false (atIndex 72)).same (state.halfRow false (atIndex 72)) = true := by decide +kernel
theorem testArm073 : (legs false (atIndex 73)).same (state.halfRow false (atIndex 73)) = true := by decide +kernel
theorem testArm074 : (legs false (atIndex 74)).same (state.halfRow false (atIndex 74)) = true := by decide +kernel
theorem testArm075 : (legs false (atIndex 75)).same (state.halfRow false (atIndex 75)) = true := by decide +kernel
theorem testArm076 : (legs false (atIndex 76)).same (state.halfRow false (atIndex 76)) = true := by decide +kernel
theorem testArm077 : (legs false (atIndex 77)).same (state.halfRow false (atIndex 77)) = true := by decide +kernel
theorem testArm078 : (legs false (atIndex 78)).same (state.halfRow false (atIndex 78)) = true := by decide +kernel
theorem testArm079 : (legs false (atIndex 79)).same (state.halfRow false (atIndex 79)) = true := by decide +kernel
theorem testArm080 : (legs false (atIndex 80)).same (state.halfRow false (atIndex 80)) = true := by decide +kernel
theorem testArm0 : ∀ y : Slot, (legs false y).same (state.block false y) = true := by
  simp_rw [← Bank.halfRow_eq]
  apply complete (fun y : Slot => (legs false y).same (state.halfRow false y) = true)
  exact ⟨testArm00,testArm01,testArm02,testArm03,testArm04,testArm05,testArm06,testArm07,testArm08,testArm09,testArm010,testArm011,testArm012,testArm013,testArm014,testArm015,testArm016,testArm017,testArm018,testArm019,testArm020,testArm021,testArm022,testArm023,testArm024,testArm025,testArm026,testArm027,testArm028,testArm029,testArm030,testArm031,testArm032,testArm033,testArm034,testArm035,testArm036,testArm037,testArm038,testArm039,testArm040,testArm041,testArm042,testArm043,testArm044,testArm045,testArm046,testArm047,testArm048,testArm049,testArm050,testArm051,testArm052,testArm053,testArm054,testArm055,testArm056,testArm057,testArm058,testArm059,testArm060,testArm061,testArm062,testArm063,testArm064,testArm065,testArm066,testArm067,testArm068,testArm069,testArm070,testArm071,testArm072,testArm073,testArm074,testArm075,testArm076,testArm077,testArm078,testArm079,testArm080,trivial⟩


end Nematic.Quilt.RightBand
