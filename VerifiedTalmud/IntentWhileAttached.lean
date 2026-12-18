import VerifiedTalmud.Catalog
/-! 50b:1. The flag says whether intent was formed while attached. Intent while attached is not intent. -/
namespace Talmud.IntentWhileAttached
open Catalog

def words : List String := ["צריכות", "מחשבה", "לכשיתלשו", "קסבר", "מחשבת", "חבור", "לא", "שמה", "מחשבה"]

abbrev counts3025 (attached : Bool) : Bool := !attached

theorem textualCase  :
    ((words.drop 0).take 3 = ["צריכות", "מחשבה", "לכשיתלשו"]) ∧
    (counts3025 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 6 = ["קסבר", "מחשבת", "חבור", "לא", "שמה", "מחשבה"]) ∧
    (counts3025 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IntentWhileAttached
