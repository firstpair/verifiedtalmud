import VerifiedTalmud.Catalog
/-! 14a:1–2. Assume an initially adequate enclosure and subsequent damage. Separate intervention by bandits from an ordinary breach. Reconstruct the challenge on the assumption that liability requires responsibility to prevent damage. -/
namespace Talmud.DaylightBreachAndAssumedResponsibility
open Catalog

def paragraph1 : List String := ["ולא", "קבל", "עליו", "שמירת", "נזקיו"]
def paragraph2 : List String := ["אי", "הכי", "אימא", "סיפא", "נפרצה", "בלילה", "או", "שפרצוה", "לסטים", "ויצתה", "והזיקה", "פטור", "הא", "ביום", "חייב", "הא", "לא", "קבל", "עליו", "שמירת", "נזקיו"]

def words : List String := paragraph1 ++ paragraph2
abbrev inferredLiability (day bandits : Bool) := day && !bandits
abbrev dutyCompatible (assumed day bandits : Bool) := !(inferredLiability day bandits) || assumed

theorem textualCase (d b : Bool) :
    ((words.drop 0).take 5 = ["ולא", "קבל", "עליו", "שמירת", "נזקיו"] ∧
     (words.drop 9).take 8 = ["נפרצה", "בלילה", "או", "שפרצוה", "לסטים", "ויצתה", "והזיקה", "פטור"]) ∧
    (inferredLiability d b = false ↔ d = false ∨ b = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases b <;> decide

theorem consequence (d b : Bool) :
    ((words.drop 17).take 9 = ["הא", "ביום", "חייב", "הא", "לא", "קבל", "עליו", "שמירת", "נזקיו"]) ∧
    (dutyCompatible false d b = false ↔ d = true ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases b <;> decide

end Talmud.DaylightBreachAndAssumedResponsibility
