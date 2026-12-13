import VerifiedTalmud.Catalog
/-! 87b:10. Rava and Rabba on the effect of remaining overnight atop the altar. -/
namespace Talmud.NightOnAltar
open Catalog

def words : List String := ["הניחא", "לרבא", "דאמר", "לינה", "מועלת", "בראש", "המזבח", "אלא", "לרבה", "דאמר", "אין", "לינה", "מועלת", "בראש", "המזבח", "ליתא", "למחשבתו"]

def named (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["לרבא"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 8).take 1 = ["לרבה"]) else
  false
def affected (p : Person) := decide (p = «rava»)

theorem positions :
    named «rava» = true ∧
    named «rabbah-b-nachmani» = true ∧
    (words.drop 3).take 4 = ["לינה", "מועלת", "בראש", "המזבח"] ∧
    (words.drop 10).take 5 = ["אין", "לינה", "מועלת", "בראש", "המזבח"] ∧
    (affected «rava» = true ∧ affected «rabbah-b-nachmani» = false) := by
  decide

theorem dependency (requiresEffect : Bool) :
    named «rava» = true ∧
    named «rabbah-b-nachmani» = true ∧
    (words.drop 15).take 2 = ["ליתא", "למחשבתו"] ∧
    (((!requiresEffect || affected «rava») ≠ (!requiresEffect || affected «rabbah-b-nachmani»)) ↔ requiresEffect = true) := by
  cases requiresEffect <;> decide

end Talmud.NightOnAltar
