import VerifiedTalmud.Catalog
/-! 134b:23. Limit the test to the two conditions mentioned in the verse and this interpretation. Assume the other requirements are satisfied. Record the stated certainty requirement. Leave any further dispute about particular cases to the ensuing discussion. -/
namespace Talmud.CertaintyInTheEighthDayReading
open Catalog

def words : List String := ["ספק", "ואנדרוגינוס", "כו':", "תנו", "רבנן", "(ויקרא", "יב,", "ג)", "ערלתו", "ערלתו", "ודאי", "דוחה", "את", "השבת"]

abbrev override1731 (eighth definite : Bool) := eighth && definite

theorem textualCase (e : Bool) :
    ((words.drop 9).take 5 = ["ערלתו", "ודאי", "דוחה", "את", "השבת"]) ∧
    (override1731 e true ≠ override1731 e false ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (d : Bool) :
    ((words.drop 0).take 2 = ["ספק", "ואנדרוגינוס"] ∧
     (words.drop 9).take 2 = ["ערלתו", "ודאי"]) ∧
    (override1731 true d = false ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.CertaintyInTheEighthDayReading
