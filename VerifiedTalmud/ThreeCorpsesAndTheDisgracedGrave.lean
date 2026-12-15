import VerifiedTalmud.Catalog
/-! 102b:7. Since the bodies were disgraced by being buried there, the place is not called a grave. The first flag marks that a tree is good, the second that it was sold. Whichever is good is good, and whichever is not will serve for firewood. -/
namespace Talmud.ThreeCorpsesAndTheDisgracedGrave
open Catalog

def words : List String := ["דרבנן", "אדרבנן", "נמי", "לא", "קשיא", "הכא", "כיון", "דמינול", "לא", "מקרי", "קבר", "התם", "מימר", "אמר", "הי", "מינייהו", "דשפיר", "שפיר", "ודלא", "שפיר", "ליהוי", "לציבי:"]

abbrev isGrave (buried disgraced : Bool) : Bool := buried && !disgraced
abbrev forFirewood (good sold : Bool) : Bool := sold && !good

theorem textualCase  :
    ((words.drop 5).take 6 = ["הכא", "כיון", "דמינול", "לא", "מקרי", "קבר"]) ∧
    (isGrave true true = false ∧ isGrave true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (g : Bool) :
    ((words.drop 14).take 8 = ["הי", "מינייהו", "דשפיר", "שפיר", "ודלא", "שפיר", "ליהוי", "לציבי:"]) ∧
    (forFirewood g true = true ↔ g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.ThreeCorpsesAndTheDisgracedGrave
