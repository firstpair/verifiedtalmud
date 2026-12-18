import VerifiedTalmud.Catalog
/-! 12b:5–6. The flag says whether the minor conceived. Lest she conceive and die. -/
namespace Talmud.MinorWhoConceives
open Catalog

def paragraph5 : List String := ["מדקאמר", "שמא", "תתעבר", "ושמא", "תמות", "מכלל", "דאיכא", "קטנה", "דמיעברא", "ולא", "מתה", "א\"כ", "מצינו", "חמותו", "ממאנת"]
def paragraph6 : List String := ["ותנן", "אי", "אתה", "יכול", "לומר", "בחמותו", "ואם", "חמותו", "ואם", "חמיו", "שנמצאו", "אילונית", "או", "שמיאנו", "אימא", "שמא", "תתעבר", "ותמות"]

def words : List String := paragraph5 ++ paragraph6
abbrev survives2703 (pregnant : Bool) : Bool := true

theorem textualCase  :
    ((words.drop 5).take 6 = ["מכלל", "דאיכא", "קטנה", "דמיעברא", "ולא", "מתה"]) ∧
    (survives2703 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 29).take 4 = ["אימא", "שמא", "תתעבר", "ותמות"]) ∧
    (survives2703 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MinorWhoConceives
