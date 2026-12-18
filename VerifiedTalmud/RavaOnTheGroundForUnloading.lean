import VerifiedTalmud.Catalog
import VerifiedTalmud.UnloadingAndAnimalSuffering
/-! 32a:22. Rava’s argument for a Torah duty concerning suffering begins at 32b:1. Compare the financial explanation raised in 32b:2. Each ground alone supports unloading in the imported model. Hold possible monetary loss fixed and vary suffering. This tests the inference without settling the legal source of the obligation. -/
namespace Talmud.RavaOnTheGroundForUnloading
open Catalog

def words : List String := ["אמר", "רבא"]

abbrev ground1392 := Talmud.UnloadingAndAnimalSuffering.unloadDuty
abbrev premise1392 := Talmud.UnloadingAndAnimalSuffering.paragraph1.take 7

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 0).take 2 = ["אמר", "רבא"]) ∧
    (premise1392 = ["מדברי","שניהם","נלמד","צער","בעלי","חיים","דאורייתא"] ∧ ground1392 true false = ground1392 false true ∧ ground1392 true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 2 = ["אמר", "רבא"]) ∧
    (ground1392 true m ≠ ground1392 false m ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.RavaOnTheGroundForUnloading
