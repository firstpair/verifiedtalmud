import VerifiedTalmud.Catalog
/-! 5b:9–10. From permitted. Proves. -/
namespace Talmud.PinchingProvesTreif
open Catalog

def paragraph9 : List String := ["מה", "לחלב", "ודם", "שכן", "באין", "מכלל", "היתר", "תאמר", "בטריפה", "שכולה", "אסורה", "ולא", "תהא", "מותרת", "לגבוה"]
def paragraph10 : List String := ["מליקה", "תוכיח", "שכולה", "איסור", "ואסורה", "להדיוט", "ומותרת", "לגבוה"]

def words : List String := paragraph9 ++ paragraph10
abbrev highPermitted4791 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 7 = ["מה", "לחלב", "ודם", "שכן", "באין", "מכלל", "היתר"]) ∧
    (highPermitted4791 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 8 = ["מליקה", "תוכיח", "שכולה", "איסור", "ואסורה", "להדיוט", "ומותרת", "לגבוה"]) ∧
    (highPermitted4791 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PinchingProvesTreif
