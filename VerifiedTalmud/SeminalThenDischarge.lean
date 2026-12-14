import VerifiedTalmud.Catalog
/-! 26a:8–9. The flag records whether immersion was already required before the second impurity appeared. The first side of the question lets the ruling depend on it. Rabbi Ḥiyya teaches that Rabbi Yehuda exempts in the second case as well. -/
namespace Talmud.SeminalThenDischarge
open Catalog

def paragraph8 : List String := ["גמ׳", "איבעיא", "להו", "בעל", "קרי", "שראה", "זיבה", "לר'", "יהודה", "מהו", "כי", "פטר", "רבי", "יהודה", "התם", "בזב", "שראה", "קרי", "דמעיקרא", "לאו", "בר", "טבילה", "הוא", "אבל", "בעל", "קרי", "שראה", "זיבה", "דמעיקרא", "בר", "טבילה", "הוא", "מחייב", "או", "דילמא", "לא", "שנא"]
def paragraph9 : List String := ["תא", "שמע", "המשמשת", "וראתה", "נדה", "צריכה", "טבילה", "ורבי", "יהודה", "פוטר", "והא", "משמשת", "וראתה", "נדה", "כבעל", "קרי", "שראה", "זיבה", "דמיא", "וקא", "פטר", "רבי", "יהודה", "ש\"מ", "תני", "רבי", "חייא", "בהדיא", "בעל", "קרי", "שראה", "זיבה", "צריך", "טבילה", "ורבי", "יהודה", "פוטר:"]

def words : List String := paragraph8 ++ paragraph9
abbrev mightObligate (initiallyRequired : Bool) := initiallyRequired
abbrev yehudaExempts (_initiallyRequired : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 11).take 3 = ["פטר", "רבי", "יהודה"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 62).take 2 = ["רבי", "חייא"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 18).take 5 = ["דמעיקרא", "לאו", "בר", "טבילה", "הוא"] ∧
     (words.drop 28).take 4 = ["דמעיקרא", "בר", "טבילה", "הוא"]) ∧
    (mightObligate a ≠ mightObligate b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 65).take 9 = ["בעל", "קרי", "שראה", "זיבה", "צריך", "טבילה", "ורבי", "יהודה", "פוטר:"]) ∧
    (yehudaExempts a = yehudaExempts b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.SeminalThenDischarge
