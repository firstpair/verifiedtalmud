import VerifiedTalmud.Catalog
/-! 84a:6. Extract the adjacent pair naming pouring and covering from the explanation. Compare the two lists in the source. Removing the scraping term alone recovers the pair. -/
namespace Talmud.TheInterveningStepInCovering
open Catalog

def words : List String := ["והשתא", "דאתית", "להכי", "אפילו", "תימא", "קדשי", "מזבח", "מי", "שאינו", "מחוסר", "אלא", "שפיכה", "וכסוי", "יצא", "זה", "שמחוסר", "שפיכה", "גרירה", "וכסוי"]

abbrev required := (words.drop 11).take 2
abbrev altarCase := words.drop 16

theorem textualCase  :
    ((words.drop 7).take 6 = ["מי", "שאינו", "מחוסר", "אלא", "שפיכה", "וכסוי"]) ∧
    (required = ["שפיכה","וכסוי"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 6 = ["יצא", "זה", "שמחוסר", "שפיכה", "גרירה", "וכסוי"]) ∧
    (altarCase ≠ required ∧ altarCase.erase "גרירה" = required ∧ altarCase.length = required.length + 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheInterveningStepInCovering
