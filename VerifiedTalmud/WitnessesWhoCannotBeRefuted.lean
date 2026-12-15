import VerifiedTalmud.Catalog
/-! 41a:14–15. The first flag marks witnesses who could themselves be executed if refuted, the second a warning. Testimony that cannot be refuted by conspiracy does not lead to her execution. The input counts her acts. Rabbi Yose son of Rabbi Yehuda executes a learned person without warning; the case is one who sinned and sinned again. -/
namespace Talmud.WitnessesWhoCannotBeRefuted
open Catalog

def paragraph14 : List String := ["הכי", "נמי", "קאמר", "מתוך", "שאין", "נהרגין", "שיכולין", "לומר", "לאוסרה", "על", "בעלה", "באנו", "אף", "היא", "אינה", "נהרגת", "דהויא", "לה", "עדות", "שאי", "אתה", "יכול", "להזימה"]
def paragraph15 : List String := ["אלא", "באשה", "חבירה", "דקיימא", "לן", "דמיקטלא", "אליבא", "דר'", "יוסי", "בר'", "יהודה", "היכי", "משכחת", "לה", "כשזינתה", "וחזרה", "וזינתה"]

def words : List String := paragraph14 ++ paragraph15
abbrev womanExecuted (witnessesExecutable warned : Bool) : Bool := witnessesExecutable && warned
abbrev learnedExecuted (times : Nat) : Bool := decide (2 ≤ times)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 30).take 4 = ["דר'", "יוסי", "בר'", "יהודה"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 12).take 4 = ["אף", "היא", "אינה", "נהרגת"]) ∧
    (womanExecuted false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence  :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 37).take 3 = ["כשזינתה", "וחזרה", "וזינתה"]) ∧
    (learnedExecuted 2 = true ∧ learnedExecuted 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WitnessesWhoCannotBeRefuted
