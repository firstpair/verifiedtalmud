import VerifiedTalmud.Catalog
/-! 58a:5–6. The flags mark that the gentile knew the barrel held wine and that he touched it. The inspector knew, and the wine was forbidden. Same flags. He did not know it was wine, and the Sages said it may be sold. The Gemara concludes this refutes Rava. -/
namespace Talmud.InspectorAndConfiscatorTouchWine
open Catalog

def paragraph5 : List String := ["מתניתא", "דאגרדמים", "עובד", "כוכבים", "שקדח", "במינקת", "והעלה", "או", "שטעם", "מן", "הכוס", "והחזירו", "לחבית", "זה", "היה", "מעשה", "ואסרוהו", "מאי", "לאו", "בהנאה", "לא", "בשתייה"]
def paragraph6 : List String := ["אי", "הכי", "ליתני", "ימכר", "כדקתני", "סיפא", "חרם", "עובד", "כוכבים", "שהושיט", "ידו", "לחבית", "וכסבור", "של", "שמן", "היא", "ונמצאת", "של", "יין", "זה", "היה", "מעשה", "ואמרו", "ימכר", "תיובתא", "דרבא", "תיובתא"]

def words : List String := paragraph5 ++ paragraph6
abbrev sellable (knewItWasWine touched : Bool) : Bool := !knewItWasWine

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 47).take 1 = ["דרבא"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 13).take 4 = ["זה", "היה", "מעשה", "ואסרוהו"]) ∧
    (sellable true t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 41).take 5 = ["זה", "היה", "מעשה", "ואמרו", "ימכר"]) ∧
    (sellable false t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.InspectorAndConfiscatorTouchWine
