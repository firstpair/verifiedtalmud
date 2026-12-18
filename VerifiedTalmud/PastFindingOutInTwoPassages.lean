import VerifiedTalmud.Catalog
/-! 9b:13. The first and third quotations share two words. The intervening verse from Job supplies the explicit reference to rain. Read with the conclusion at 9b:12. The shared phrase needs its two contexts to compare rain with creation. The parenthetical psalm adds the image of mountains. -/
namespace Talmud.PastFindingOutInTwoPassages
open Catalog

def words : List String := ["שנאמר", "(איוב", "ט,", "י)", "עושה", "גדולות", "עד", "אין", "חקר", "וכתיב", "(איוב", "ה,", "י)", "הנותן", "מטר", "על", "פני", "ארץ", "וכתיב", "להלן", "(ישעיהו", "מ,", "כח)", "הלא", "ידעת", "אם", "לא", "שמעת", "אלהי", "עולם", "ה'", "אין", "חקר", "לתבונתו", "(וכתיב", "(תהלים", "סה,", "ז)", "מכין", "הרים", "בכחו", "וגו')"]

abbrev comparison1747 (shared rain creation : Bool) := shared && rain && creation

def inPassage (p : Person) : Bool :=
  if p = «book-of-job» then decide ((words.drop 1).take 3 = ["(איוב", "ט,", "י)"]) else
  if p = «isaiah» then decide ((words.drop 20).take 3 = ["(ישעיהו", "מ,", "כח)"]) else
  false

theorem textualCase  :
    (inPassage «book-of-job» = true ∧
     inPassage «isaiah» = true ∧
     (words.drop 4).take 5 = ["עושה", "גדולות", "עד", "אין", "חקר"]) ∧
    ((words.drop 7).take 2 = (words.drop 31).take 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (rain creation : Bool) :
    (inPassage «book-of-job» = true ∧
     inPassage «isaiah» = true ∧
     (words.drop 13).take 5 = ["הנותן", "מטר", "על", "פני", "ארץ"] ∧
     (words.drop 31).take 3 = ["אין", "חקר", "לתבונתו"] ∧
     (words.drop 38).take 3 = ["מכין", "הרים", "בכחו"]) ∧
    (comparison1747 true rain creation = true ↔ rain = true ∧ creation = true) := by
  refine ⟨by decide, ?_⟩
  cases rain <;> cases creation <;> decide

end Talmud.PastFindingOutInTwoPassages
