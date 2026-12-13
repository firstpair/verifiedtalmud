import VerifiedTalmud.Catalog
/-! 27b:6. The deadline expired without payment. The dispute concerns release of the document. -/
namespace Talmud.ConditionalDocument
open Catalog

def words : List String := ["הגיע", "זמן", "ולא", "נתן", "רבי", "יוסי", "אומר", "יתן", "ורבי", "יהודה", "אומר", "לא", "יתן", "ואמר", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה", "אמר", "רב", "אין", "הלכה", "כרבי", "יוסי", "דאמר", "אסמכתא", "קניא"]

def release (p : Person) := if p = «rabbi-yose-b-chalafta» then (words.drop 7).take 1 else if p = «rabbi-yehudah-b-ilai» then (words.drop 11).take 2 else []
def rejected (a b c : Person) : Option Person :=
  if (a,b,c) = («rav-nachman-b-yaakov»,«rabbah-b-avuha»,«rav») then some «rabbi-yose-b-chalafta» else none
theorem negative : release «rabbi-yehudah-b-ilai» = "לא" :: release «rabbi-yose-b-chalafta» ∧ release «rabbi-yose-b-chalafta» = ["יתן"] := by decide
theorem chain : rejected «rav-nachman-b-yaakov» «rabbah-b-avuha» «rav» = some «rabbi-yose-b-chalafta» ∧ (words.drop 22).take 4 = ["אין","הלכה","כרבי","יוסי"] := by decide
theorem remaining (p : Person) (h : p = «rabbi-yose-b-chalafta» ∨ p = «rabbi-yehudah-b-ilai») :
    rejected «rav-nachman-b-yaakov» «rabbah-b-avuha» «rav» ≠ some p ↔ release p = ["לא","יתן"] := by rcases h with rfl|rfl <;> decide

end Talmud.ConditionalDocument
