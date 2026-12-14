import VerifiedTalmud.Catalog
/-! 6a:5. The flag records that he declares he set it aside with the intent of a Jew. The alternative applies in every other case, out of concern for a private dedication to Heaven. -/
namespace Talmud.GentileTerumaIntent
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "עובד", "כוכבים", "שהפריש", "תרומה", "מכריו", "בודקין", "אותו", "אי", "בדעת", "ישראל", "הפרישה", "תינתן", "לכהן", "ואם", "לאו", "טעונה", "גניזה", "חיישינן", "שמא", "בלבו", "לשמים"]

abbrev toPriest (israelIntent : Bool) := israelIntent

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 2).take 1 = ["יהודה"]) else
  if p = «rav» then decide ((words.drop 3).take 3 = ["אמר", "רב", "עובד"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 12).take 6 = ["אי", "בדעת", "ישראל", "הפרישה", "תינתן", "לכהן"]) ∧
    (toPriest i = true ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (i : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 18).take 4 = ["ואם", "לאו", "טעונה", "גניזה"]) ∧
    (toPriest i = false ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.GentileTerumaIntent
