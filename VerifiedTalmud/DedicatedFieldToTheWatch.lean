import VerifiedTalmud.Catalog
/-! 28b:1. The flag says whether it is a field. “To the priest” from the convert’s robbery. -/
namespace Talmud.DedicatedFieldToTheWatch
open Catalog

def words : List String := ["לך", "יהיה", "החרים", "שדותיו", "נותנן", "לכהן", "שבאותו", "משמר", "שנאמר", "(ויקרא", "כז,", "כא)", "כשדה", "החרם", "לכהן", "תהיה", "אחוזתו", "וגמר", "לכהן", "לכהן", "מגזל", "הגר"]

abbrev recipient2981 (field : Bool) : String := if field then "priest of the watch" else "any priest"

theorem textualCase  :
    ((words.drop 2).take 6 = ["החרים", "שדותיו", "נותנן", "לכהן", "שבאותו", "משמר"]) ∧
    (recipient2981 true = "priest of the watch") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 5 = ["וגמר", "לכהן", "לכהן", "מגזל", "הגר"]) ∧
    (recipient2981 true = "priest of the watch") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DedicatedFieldToTheWatch
