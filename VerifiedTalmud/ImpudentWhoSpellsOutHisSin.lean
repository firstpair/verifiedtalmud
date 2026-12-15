import VerifiedTalmud.Catalog
/-! 34b:31. One who specifies his sin. The statement is Rav Kahana’s, left unnamed by convention. The first flag marks a sin kept covered, the second a sin spelled out. “Happy is he whose sin is covered” praises concealment. -/
namespace Talmud.ImpudentWhoSpellsOutHisSin
open Catalog

def words : List String := ["ואמר", "רב", "כהנא", "חציף", "עלי", "מאן", "דמפרש", "חטאיה", "שנאמר", "(תהלים", "לב,", "א)", "אשרי", "נשוי", "פשע", "כסוי", "חטאה:"]

abbrev praised (sinCovered specified : Bool) : Bool := sinCovered && !specified

theorem textualCase (c : Bool) :
    ((words.drop 3).take 5 = ["חציף", "עלי", "מאן", "דמפרש", "חטאיה"]) ∧
    (praised c true = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    ((words.drop 12).take 4 = ["אשרי", "נשוי", "פשע", "כסוי"]) ∧
    (praised true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ImpudentWhoSpellsOutHisSin
