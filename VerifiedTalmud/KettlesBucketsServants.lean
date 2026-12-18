import VerifiedTalmud.Catalog
/-! 68a:1. Come back tomorrow, hinting she had not washed her hair by day. She lacked none of the three, so she could wash and immerse that night. -/
namespace Talmud.KettlesBucketsServants
open Catalog

def words : List String := ["תסגי", "אייתי", "למחר", "וידע", "מאי", "קאמרה", "ליה", "אמר", "דודי", "חסרת", "טשטקי", "חסרת", "עבדי", "חסרת"]

abbrev lacking2412 : List String := ["kettles","buckets","servants"]

theorem textualCase  :
    ((words.drop 0).take 3 = ["תסגי", "אייתי", "למחר"]) ∧
    (lacking2412.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 6 = ["דודי", "חסרת", "טשטקי", "חסרת", "עבדי", "חסרת"]) ∧
    (lacking2412 = ["kettles","buckets","servants"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KettlesBucketsServants
