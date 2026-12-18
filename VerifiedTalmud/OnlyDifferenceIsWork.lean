import VerifiedTalmud.Catalog
/-! 13b:13. The flag says whether these are the middle three fasts. Forbidden. -/
namespace Talmud.OnlyDifferenceIsWork
open Catalog

def words : List String := ["ולא", "והא", "אין", "בין", "קתני", "אין", "בין", "ג'", "ראשונות", "לג'", "אמצעיות", "אלא", "שבאלו", "מותרין", "בעשיית", "מלאכה", "ובאלו", "אסורין", "בעשיית", "מלאכה", "הא", "לכ\"ד", "זה", "וזה", "שוין"]

abbrev workForbidden2334 (middle : Bool) := middle

theorem textualCase  :
    ((words.drop 12).take 4 = ["שבאלו", "מותרין", "בעשיית", "מלאכה"]) ∧
    (workForbidden2334 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 16).take 4 = ["ובאלו", "אסורין", "בעשיית", "מלאכה"]) ∧
    (workForbidden2334 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OnlyDifferenceIsWork
