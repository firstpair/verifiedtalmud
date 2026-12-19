import VerifiedTalmud.Catalog
/-! 24a:1. The flag says whether the union is forbidden. They neither drink nor collect. -/
namespace Talmud.ForbiddenUnionsNoWater
open Catalog

def words : List String := ["ונתינה", "לישראל", "ובת", "ישראל", "לממזר", "ולנתין", "לא", "שותות", "ולא", "נוטלות", "כתובה"]

abbrev drinks3501 (forbiddenUnion : Bool) : Bool := !forbiddenUnion

theorem textualCase  :
    ((words.drop 0).take 6 = ["ונתינה", "לישראל", "ובת", "ישראל", "לממזר", "ולנתין"]) ∧
    (drinks3501 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 5 = ["לא", "שותות", "ולא", "נוטלות", "כתובה"]) ∧
    (drinks3501 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ForbiddenUnionsNoWater
