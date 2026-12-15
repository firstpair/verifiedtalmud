import VerifiedTalmud.Catalog
/-! 79a:5. The later act is slaughter or sale. Hold the animal and all other requirements fixed. Both flags are relative to the owner’s premises. This concerns only the enhanced payment. -/
namespace Talmud.WhereTheTwoActsOccur
open Catalog

def words : List String := ["מתני׳", "גנב", "ברשות", "הבעלים", "וטבח", "ומכר", "חוץ", "מרשותם", "או", "שגנב", "חוץ", "מרשותם", "וטבח", "ומכר", "ברשותם", "או", "שגנב", "וטבח", "ומכר", "חוץ", "מרשותם", "משלם", "תשלומי", "ארבעה", "וחמשה", "אבל", "גנב", "וטבח", "ומכר", "ברשותם", "פטור"]

abbrev multipleDue (takingOutside laterOutside : Bool) := takingOutside || laterOutside

theorem textualCase (a b : Bool) :
    ((words.drop 1).take 7 = ["גנב", "ברשות", "הבעלים", "וטבח", "ומכר", "חוץ", "מרשותם"] ∧
     (words.drop 8).take 7 = ["או", "שגנב", "חוץ", "מרשותם", "וטבח", "ומכר", "ברשותם"]) ∧
    (multipleDue a b = multipleDue b a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    ((words.drop 15).take 10 = ["או", "שגנב", "וטבח", "ומכר", "חוץ", "מרשותם", "משלם", "תשלומי", "ארבעה", "וחמשה"] ∧
     (words.drop 25).take 6 = ["אבל", "גנב", "וטבח", "ומכר", "ברשותם", "פטור"]) ∧
    (multipleDue a b = false ↔ a = false ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.WhereTheTwoActsOccur
