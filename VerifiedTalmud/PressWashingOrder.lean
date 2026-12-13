import VerifiedTalmud.Catalog
/-! 75a:1. The reconciliation concerns the first two steps of cleansing a winepress. -/
namespace Talmud.PressWashingOrder
open Catalog

def words : List String := ["רב", "אמר", "במים", "והוא", "הדין", "לאפר", "רבה", "בר", "בר", "חנה", "אמר", "לאפר", "והוא", "הדין", "למים", "ולא", "פליגי", "הא", "ברטיבתא", "הא", "ביבשתא"]

def named (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 2 = ["רב", "אמר"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 6).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  false
def waterFirst (dry : Bool) := dry
def waterSecond (dry : Bool) := !dry

theorem sequence (d : Bool) :
    named «rav» = true ∧
    named «rabbah-bar-bar-chanah» = true ∧
    (words.drop 2).take 4 = ["במים", "והוא", "הדין", "לאפר"] ∧
    (words.drop 11).take 4 = ["לאפר", "והוא", "הדין", "למים"] ∧
    (waterFirst d ≠ waterSecond d) := by
  cases d <;> decide

theorem condition (a b : Bool) :
    named «rav» = true ∧
    named «rabbah-bar-bar-chanah» = true ∧
    (words.drop 15).take 6 = ["ולא", "פליגי", "הא", "ברטיבתא", "הא", "ביבשתא"] ∧
    (waterFirst a ≠ waterFirst b ↔ a ≠ b) := by
  cases a <;> cases b <;> decide

end Talmud.PressWashingOrder
