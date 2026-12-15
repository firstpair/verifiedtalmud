import VerifiedTalmud.Catalog
/-! 8a:18. Hold fixed the intervening lapse. Track only this case of personal liability. A candidate universal discharge would include the doubly aware individual, contrary to the personal obligation. -/
namespace Talmud.TwoAwarenessPointsAndTheIndividualOffering
open Catalog

def words : List String := ["אמר", "מר", "יכול", "על", "כל", "טומאות", "שבקודש", "יהא", "שעיר", "זה", "מכפר", "ת\"ל", "מפשעיהם", "לכל", "חטאתם", "וגו'", "מאי", "ניהו", "יש", "בה", "ידיעה", "בתחלה", "ויש", "בה", "ידיעה", "בסוף", "האי", "בר", "קרבן", "הוא"]

abbrev individualCase (start finish : Bool) := start && finish

theorem textualCase (s f : Bool) :
    ((words.drop 18).take 8 = ["יש", "בה", "ידיעה", "בתחלה", "ויש", "בה", "ידיעה", "בסוף"]) ∧
    (individualCase s f = true ↔ s = true ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases f <;> decide

theorem consequence (u : Bool) :
    ((words.drop 26).take 4 = ["האי", "בר", "קרבן", "הוא"]) ∧
    (u ≠ individualCase true true ↔ u = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.TwoAwarenessPointsAndTheIndividualOffering
