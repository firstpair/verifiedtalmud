import VerifiedTalmud.Catalog
/-! 7a:19–20. The flag says whether the mother died naturally. She dies first. -/
namespace Talmud.WhoDiesFirst
open Catalog

def paragraph19 : List String := ["הני", "מילי", "לגבי", "מיתה", "איידי", "דוולד", "זוטרא", "חיותיה", "עיילא", "טיפה", "דמלאך", "המות", "ומחתך", "להו", "לסימנין", "אבל", "נהרגה", "היא", "מתה", "ברישא"]
def paragraph20 : List String := ["והא", "הוה", "עובדא", "ופרכיס", "עד", "תלת", "פרכוסי", "מידי", "דהוי", "אזנב", "הלטאה", "דמפרכסת"]

def words : List String := paragraph19 ++ paragraph20
abbrev fetusFirst2297 (natural : Bool) := natural

theorem textualCase  :
    ((words.drop 0).take 4 = ["הני", "מילי", "לגבי", "מיתה"]) ∧
    (fetusFirst2297 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 5 = ["אבל", "נהרגה", "היא", "מתה", "ברישא"]) ∧
    (fetusFirst2297 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhoDiesFirst
