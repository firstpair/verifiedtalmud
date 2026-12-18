import VerifiedTalmud.Catalog
/-! 24b:3–4. The flag says whether it is an oath. Forbidden. -/
namespace Talmud.ExaggerationVowsAndOaths
open Catalog

def paragraph3 : List String := ["מתני׳", "נדרי", "הבאי", "אמר", "קונם", "אם", "לא", "ראיתי", "בדרך", "הזה", "כעולי", "מצרים", "אם", "לא", "ראיתי", "נחש", "כקורת", "בית", "הבד"]
def paragraph4 : List String := ["גמ׳", "תנא", "נדרי", "הבאי", "מותרין", "שבועות", "הבאי", "אסורין"]

def words : List String := paragraph3 ++ paragraph4
abbrev forbidden3358 (oath : Bool) : Bool := oath

theorem textualCase  :
    ((words.drop 1).take 11 = ["נדרי", "הבאי", "אמר", "קונם", "אם", "לא", "ראיתי", "בדרך", "הזה", "כעולי", "מצרים"]) ∧
    (forbidden3358 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 20).take 7 = ["תנא", "נדרי", "הבאי", "מותרין", "שבועות", "הבאי", "אסורין"]) ∧
    (forbidden3358 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ExaggerationVowsAndOaths
