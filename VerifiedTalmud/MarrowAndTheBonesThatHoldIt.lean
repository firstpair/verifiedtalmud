import VerifiedTalmud.Catalog
/-! 83a:7. Hold the status of the marrow fixed while varying whether its container shares that status. Treat the two proposed grounds as exhaustive only within this inference. Do not settle subsequent objections. -/
namespace Talmud.MarrowAndTheBonesThatHoldIt
open Catalog

def words : List String := ["אי", "אמרת", "בשלמא", "שימוש", "נותר", "מילתא", "היא", "אמטו", "להכי", "בעי", "שריפה", "אלא", "אי", "אמרת", "שימוש", "נותר", "לאו", "מילתא", "היא", "למה", "להו", "שריפה", "נתברינהו", "ונחלצה", "למוח", "דידהו", "ונשרפיה", "ונשדינהו", "לדידהו", "אלא", "לאו", "שמע", "מינה", "שימוש", "נותר", "מילתא", "היא"]

abbrev burn (marrow containerSignificant : Bool) := marrow || containerSignificant

theorem textualCase (s : Bool) :
    ((words.drop 3).take 8 = ["שימוש", "נותר", "מילתא", "היא", "אמטו", "להכי", "בעי", "שריפה"] ∧
     (words.drop 22).take 5 = ["נתברינהו", "ונחלצה", "למוח", "דידהו", "ונשרפיה"]) ∧
    (burn true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    ((words.drop 27).take 2 = ["ונשדינהו", "לדידהו"] ∧
     (words.drop 29).take 8 = ["אלא", "לאו", "שמע", "מינה", "שימוש", "נותר", "מילתא", "היא"]) ∧
    (burn false s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.MarrowAndTheBonesThatHoldIt
