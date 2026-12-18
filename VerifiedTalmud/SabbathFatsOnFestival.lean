import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 59b:9–10. The flag records that the fourteenth fell on the Sabbath, so the fats are offered on the festival. The reply that follows calls the reading forced because it limits the verse to one calendar case. -/
namespace Talmud.SabbathFatsOnFestival
open Catalog

def paragraph9 : List String := ["אמר", "ליה", "כבר", "רמייה", "ניהליה", "רב", "אבא", "בר", "חייא", "לר'", "אבהו", "ושני", "ליה", "הכא", "בארבעה", "עשר", "שחל", "להיות", "בשבת", "עסקינן", "דחלבי", "שבת", "קריבין", "ביום", "טוב"]
def paragraph10 : List String := ["אמר", "ליה", "משום", "דחלבי", "שבת", "קריבין", "ביום", "טוב", "אנן", "ניקו", "ונימא", "ליה", "דהאי", "קרא", "בארבעה", "עשר", "שחל", "להיות", "בשבת", "הוא", "דכתיב", "אמר", "ליה", "שבקיה", "לקרא", "דהוא", "דחיק", "ומוקים", "אנפשיה:"]

def words : List String := paragraph9 ++ paragraph10
abbrev fatsNextDay (fourteenthOnSabbath : Bool) := fourteenthOnSabbath

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 10).take 1 = ["אבהו"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-abba-b-hiyya» then decide ((paragraph9.drop 5).take 4 = ["רב", "אבא", "בר", "חייא"]) else
  false

theorem textualCase (s : Bool) :
    (participant «rav-abba-b-hiyya» = true) ∧
    ((inPassage «rabbi-abahu» = true ∧
     (words.drop 14).take 6 = ["בארבעה", "עשר", "שחל", "להיות", "בשבת", "עסקינן"]) ∧
    (fatsNextDay s = true ↔ s = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (participant «rav-abba-b-hiyya» = true) ∧
    ((inPassage «rabbi-abahu» = true ∧
     (words.drop 20).take 5 = ["דחלבי", "שבת", "קריבין", "ביום", "טוב"]) ∧
    (fatsNextDay false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SabbathFatsOnFestival
