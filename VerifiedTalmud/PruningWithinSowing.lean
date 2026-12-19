import VerifiedTalmud.Catalog
/-! 3a:1–2. Not forbidden. Within sowing. -/
namespace Talmud.PruningWithinSowing
open Catalog

def paragraph1 : List String := ["תולדות", "לא", "אסר", "רחמנא", "דכתיב", "(ויקרא", "כה,", "ד)", "ובשנה", "השביעית", "שבת", "שבתון", "יהיה", "לארץ", "שדך", "לא", "תזרע", "וגו'"]
def paragraph2 : List String := ["מכדי", "זמירה", "בכלל", "זריעה", "ובצירה", "בכלל", "קצירה", "למאי", "הלכתא", "כתבינהו", "רחמנא"]

def words : List String := paragraph1 ++ paragraph2
abbrev subcategories3921 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 4 = ["תולדות", "לא", "אסר", "רחמנא"]) ∧
    (subcategories3921 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 18).take 7 = ["מכדי", "זמירה", "בכלל", "זריעה", "ובצירה", "בכלל", "קצירה"]) ∧
    (subcategories3921 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PruningWithinSowing
