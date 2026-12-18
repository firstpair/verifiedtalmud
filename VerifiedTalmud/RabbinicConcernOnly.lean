import VerifiedTalmud.Catalog
/-! 60a:10–11. The flag says whether the concern is by Torah law. Rabbinic. -/
namespace Talmud.RabbinicConcernOnly
open Catalog

def paragraph10 : List String := ["ונגזור", "מהיום", "אם", "מתי", "דתחלוץ", "אטו", "מהיום", "ולאחר", "מיתה", "אם", "אתה", "אומר", "חולצת", "מתייבמת"]
def paragraph11 : List String := ["הכא", "נמי", "אם", "אתה", "אומר", "חולצת", "מתייבמת", "תתייבם", "ואין", "בכך", "כלום", "חששא", "דרבנן", "הוא"]

def words : List String := paragraph10 ++ paragraph11
abbrev decree3354 (torahConcern : Bool) : Bool := torahConcern

theorem textualCase  :
    ((words.drop 0).take 5 = ["ונגזור", "מהיום", "אם", "מתי", "דתחלוץ"]) ∧
    (decree3354 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 25).take 3 = ["חששא", "דרבנן", "הוא"]) ∧
    (decree3354 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RabbinicConcernOnly
