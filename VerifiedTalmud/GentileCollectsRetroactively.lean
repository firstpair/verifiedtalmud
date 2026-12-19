import VerifiedTalmud.Catalog
/-! 31a:8–9. Benefit permitted. Deposited. -/
namespace Talmud.GentileCollectsRetroactively
open Catalog

def paragraph8 : List String := ["תנן", "נכרי", "שהלוה", "את", "ישראל", "על", "חמצו", "אחר", "הפסח", "מותר", "בהנאה", "אי", "אמרת", "בשלמא", "למפרע", "הוא", "גובה", "אמטו", "להכי", "מותר", "בהנאה"]
def paragraph9 : List String := ["אלא", "אי", "אמרת", "מכאן", "ולהבא", "הוא", "גובה", "אמאי", "מותר", "בהנאה", "ברשותא", "דישראל", "הוה", "קאי", "הכא", "במאי", "עסקינן", "כשהרהינו", "אצלו"]

def words : List String := paragraph8 ++ paragraph9
abbrev permitted4907 : Bool := true

theorem textualCase  :
    ((words.drop 7).take 4 = ["אחר", "הפסח", "מותר", "בהנאה"]) ∧
    (permitted4907 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 35).take 5 = ["הכא", "במאי", "עסקינן", "כשהרהינו", "אצלו"]) ∧
    (permitted4907 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GentileCollectsRetroactively
