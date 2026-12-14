import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 20a:5–6. The flags mark following Beit Hillel and deriving obligatory offerings from gift offerings. For Beit Shammai, who do not derive, the verse is needed to require leaning on an obligatory burnt-offering. Beit Hillel derive obligatory peace-offerings from gift peace-offerings, so they would derive the obligatory burnt-offering from the gift burnt-offering without a verse. -/
namespace Talmud.LeaningOnObligatoryBurntOffering
open Catalog

def paragraph5 : List String := ["תני", "תנא", "קמיה", "דר'", "יצחק", "בר", "אבא", "(ויקרא", "ט,", "טז)", "ויקרב", "את", "העולה", "ויעשה", "כמשפט", "כמשפט", "עולת", "נדבה", "למד", "על", "עולת", "חובה", "שטעונה", "סמיכה"]
def paragraph6 : List String := ["א\"ל", "דאמר", "לך", "מני", "בית", "שמאי", "היא", "דלא", "גמרי", "שלמי", "חובה", "משלמי", "נדבה", "דאי", "בית", "הלל", "כיון", "דגמרי", "שלמי", "חובה", "משלמי", "נדבה", "עולת", "חובה", "נמי", "לא", "תבעי", "קרא", "דגמרי", "מעולת", "נדבה"]

def words : List String := paragraph5 ++ paragraph6
abbrev verseNeeded (followsHillel derivesFromGift : Bool) : Bool := !(followsHillel && derivesFromGift)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak-b-abba» then decide ((words.drop 4).take 3 = ["יצחק", "בר", "אבא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yitzhak-b-abba» = true ∧
     (words.drop 15).take 9 = ["כמשפט", "עולת", "נדבה", "למד", "על", "עולת", "חובה", "שטעונה", "סמיכה"]) ∧
    (verseNeeded false d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (h d : Bool) :
    (inPassage «rabbi-yitzhak-b-abba» = true ∧
     (words.drop 37).take 3 = ["דאי", "בית", "הלל"] ∧
     (words.drop 46).take 6 = ["עולת", "חובה", "נמי", "לא", "תבעי", "קרא"]) ∧
    (verseNeeded h d = false ↔ h = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases d <;> decide

end Talmud.LeaningOnObligatoryBurntOffering
