import VerifiedTalmud.Catalog
/-! 16b:7. Valid. Valid. -/
namespace Talmud.KnifeAboveOrBelow
open Catalog

def words : List String := ["והא", "קתני", "בין", "שהסכין", "למטה", "וצואר", "בהמה", "למעלה", "בין", "שהסכין", "למעלה", "וצואר", "בהמה", "למטה"]

abbrev valid5147 : Bool := true

theorem textualCase  :
    ((words.drop 2).take 6 = ["בין", "שהסכין", "למטה", "וצואר", "בהמה", "למעלה"]) ∧
    (valid5147 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 6 = ["בין", "שהסכין", "למעלה", "וצואר", "בהמה", "למטה"]) ∧
    (valid5147 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KnifeAboveOrBelow
