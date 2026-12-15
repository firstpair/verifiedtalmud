import VerifiedTalmud.Catalog
/-! 146a:9. For a returnable principal, compare assigning its entire appreciation to him with assigning it to her. The alternatives rely respectively on return and liability for loss. A zero increase hides the difference. The calculation does not settle the dilemma. -/
namespace Talmud.AppreciationOfReturnedBetrothalPresents
open Catalog

def words : List String := ["איבעיא", "להו", "מהו", "שישלש", "שבח", "סבלונות", "מהו", "כיון", "דאי", "איתנהו", "לדידיה", "הדרי", "ברשותיה", "שבוח", "או", "דלמא", "כיון", "דאי", "אבדי", "או", "מגנבי", "בעי", "שלומי", "ליה", "ברשותא", "דידה", "שבוח", "תיקו"]

abbrev claim75 (his : Bool) (base gain : Nat) := if his then base + gain else base

theorem textualCase (p g : Nat) :
    ((words.drop 4).take 3 = ["שבח", "סבלונות", "מהו"] ∧
     (words.drop 7).take 7 = ["כיון", "דאי", "איתנהו", "לדידיה", "הדרי", "ברשותיה", "שבוח"] ∧
     (words.drop 14).take 13 = ["או", "דלמא", "כיון", "דאי", "אבדי", "או", "מגנבי", "בעי", "שלומי", "ליה", "ברשותא", "דידה", "שבוח"]) ∧
    (claim75 true p g - claim75 false p g = g) := by
  refine ⟨by decide, ?_⟩
  simp [claim75]

theorem consequence (p g : Nat) :
    ((words.drop 24).take 4 = ["ברשותא", "דידה", "שבוח", "תיקו"]) ∧
    (claim75 true p g = claim75 false p g ↔ g = 0) := by
  refine ⟨by decide, ?_⟩
  simp [claim75]

end Talmud.AppreciationOfReturnedBetrothalPresents
