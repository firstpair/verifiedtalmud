import VerifiedTalmud.Catalog
/-! 110a:4. Read the two voices in this historical passage as assigning opposite effects to the first proposal. Test consistency of the narrative claims alone. They supply no evidence of efficacy. Formalize only the story’s temporal distinction. In its account an initial departure is compatible with a return. This is a reading of folklore, without medical implications. -/
namespace Talmud.RivalReportsInTheSnakeNarrative
open Catalog

def words : List String := ["מאי", "תקנתה", "תשמש", "קמיה", "איכא", "דאמרי", "כ\"ש", "דתקיף", "ליה", "יצריה", "אלא", "תשקול", "ממזיה", "ומטופרה", "ותשדי", "ביה", "ותימא", "דישתנא", "אנא", "האי", "איתתא", "דעייל", "בה", "חיויא", "ליפסעה", "ולתבוה", "אתרתי", "חביתא", "וליתי", "בישרא", "שמנה", "ולישדי", "אגומרי", "וליתי", "אגנא", "דתחלי", "וחמרא", "ריחתנא", "ולותבו", "התם", "וליטרוקינהו", "בהדי", "הדדי", "ולינקוט", "צבתא", "בידה", "דכי", "מירח", "ריחא", "נפיק", "ואתי", "ולישקליה", "וליקלייה", "בנורא", "דאי", "לא", "הדר", "עילוה:"]

inductive Reaction where
  | deters | intensifies
  deriving DecidableEq
def accepts (r : Reaction) := r == .deters
def persists (emerged returned : Bool) := !emerged || returned

theorem textualCase (r : Reaction) :
    ((words.drop 0).take 2 = ["מאי", "תקנתה"] ∧
     (words.drop 4).take 6 = ["איכא", "דאמרי", "כ\"ש", "דתקיף", "ליה", "יצריה"]) ∧
    ((accepts r = false ↔ r = .intensifies) ∧ ¬ (r = .deters ∧ r = .intensifies)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (leaves returns : Bool) :
    ((words.drop 49).take 2 = ["נפיק", "ואתי"] ∧
     (words.drop 54).take 4 = ["דאי", "לא", "הדר", "עילוה:"]) ∧
    (persists leaves returns = false ↔ leaves = true ∧ returns = false) := by
  refine ⟨by decide, ?_⟩
  cases leaves <;> cases returns <;> decide

end Talmud.RivalReportsInTheSnakeNarrative
