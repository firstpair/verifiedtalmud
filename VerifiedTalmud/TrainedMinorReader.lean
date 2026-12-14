import VerifiedTalmud.Catalog
/-! 15b:4–5. Each flag is true when the clause follows Rabbi Yehuda. The objection takes the clauses to have different authors. The proposed emendation attributes the whole teaching to Rabbi Yehuda and distinguishes two kinds of minor. -/
namespace Talmud.TrainedMinorReader
open Catalog

def paragraph4 : List String := ["ומי", "מצית", "לאוקמה", "כרבי", "יהודה", "והא", "מדקתני", "סיפא", "רבי", "יהודה", "מכשיר", "בקטן", "מכלל", "דרישא", "לאו", "רבי", "יהודה", "היא"]
def paragraph5 : List String := ["ודילמא", "כולה", "ר'", "יהודה", "היא", "ותרי", "גווני", "קטן", "וחסורי", "מחסרא", "והכי", "קתני", "הכל", "כשרין", "לקרות", "את", "המגילה", "חוץ", "מחש\"ו", "בד\"א", "בקטן", "שלא", "הגיע", "לחנוך", "אבל", "קטן", "שהגיע", "לחנוך", "אפילו", "לכתחלה", "כשר", "דברי", "רבי", "יהודה", "שרבי", "יהודה", "מכשיר", "בקטן"]

def words : List String := paragraph4 ++ paragraph5
abbrev sameAuthor (first last : Bool) := first == last
abbrev fit (minor trained : Bool) := !minor || trained

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 4).take 1 = ["יהודה"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 12).take 6 = ["מכלל", "דרישא", "לאו", "רבי", "יהודה", "היא"]) ∧
    (sameAuthor a b = false ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 38).take 11 = ["בקטן", "שלא", "הגיע", "לחנוך", "אבל", "קטן", "שהגיע", "לחנוך", "אפילו", "לכתחלה", "כשר"]) ∧
    (fit true t = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TrainedMinorReader
