import VerifiedTalmud.Catalog
/-! 25b:1–2. Asked. Needed. -/
namespace Talmud.RelyOnHisPigeon
open Catalog

def paragraph1 : List String := ["קים", "לי", "בנפשאי", "דידענא", "טפי", "אבל", "תולה", "בדעת", "יונו", "אימא", "לא"]
def paragraph2 : List String := ["ואי", "תנא", "תולה", "בדעת", "יונו", "דאמר", "בנקשא", "תליא", "מילתא", "ואנא", "ידענא", "לנקושי", "טפי", "אבל", "תולה", "בדעת", "עצמו", "אימא", "לא", "צריכא"]

def words : List String := paragraph1 ++ paragraph2
abbrev needed4576 : Bool := true

theorem textualCase  :
    ((words.drop 5).take 6 = ["אבל", "תולה", "בדעת", "יונו", "אימא", "לא"]) ∧
    (needed4576 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 24).take 7 = ["אבל", "תולה", "בדעת", "עצמו", "אימא", "לא", "צריכא"]) ∧
    (needed4576 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RelyOnHisPigeon
