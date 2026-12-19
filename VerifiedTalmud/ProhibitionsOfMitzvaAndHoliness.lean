import VerifiedTalmud.Catalog
/-! 20a:8. Secondary relatives. Widow to high priest. -/
namespace Talmud.ProhibitionsOfMitzvaAndHoliness
open Catalog

def words : List String := ["איסור", "מצוה", "שניות", "מדברי", "סופרים", "איסור", "קדושה", "אלמנה", "לכ\"ג", "גרושה", "וחלוצה", "לכהן", "הדיוט", "ממזרת", "ונתינה", "לישראל", "ובת", "ישראל", "לנתין", "וממזר:"]

abbrev scribal4608 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["איסור", "מצוה", "שניות", "מדברי", "סופרים"]) ∧
    (scribal4608 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 4 = ["איסור", "קדושה", "אלמנה", "לכ\"ג"]) ∧
    (scribal4608 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ProhibitionsOfMitzvaAndHoliness
