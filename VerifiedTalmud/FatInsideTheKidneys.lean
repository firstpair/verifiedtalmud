import VerifiedTalmud.Catalog
/-! 93a:1. The first flag marks fat lying on the loins or kidneys, the second fat covered by flesh. Covered fat is permitted. The first flag marks fat upon the kidneys, the second fat enclosed within them, treated like fat covered by flesh. The Torah forbids the fat upon the kidneys, not that within; fat not on the organ is not forbidden by this verse. -/
namespace Talmud.FatInsideTheKidneys
open Catalog

def words : List String := ["חלב", "שהבשר", "חופה", "אותו", "מותר", "אלמא", "שעל", "הכסלים", "אמר", "רחמנא", "ולא", "שבתוך", "הכסלים", "הכא", "נמי", "שעל", "הכליות", "אמר", "רחמנא", "ולא", "שבתוך", "הכליות"]

abbrev forbiddenFat (onOrgan coveredByFlesh : Bool) := onOrgan && !coveredByFlesh

theorem textualCase (o : Bool) :
    ((words.drop 0).take 5 = ["חלב", "שהבשר", "חופה", "אותו", "מותר"]) ∧
    (forbiddenFat o true = false ∧ forbiddenFat true false = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (c : Bool) :
    ((words.drop 15).take 7 = ["שעל", "הכליות", "אמר", "רחמנא", "ולא", "שבתוך", "הכליות"]) ∧
    (forbiddenFat true true = false ∧ forbiddenFat false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.FatInsideTheKidneys
