import VerifiedTalmud.Catalog
/-! 25a:6. Stringent. Needed. -/
namespace Talmud.FieldStringency
open Catalog

def words : List String := ["ואי", "אשמעינן", "שדה", "משום", "דלחומרא", "אי", "נמי", "כתחילה", "אבל", "הכא", "אימא", "לא", "צריכא:"]

abbrev needed5045 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["ואי", "אשמעינן", "שדה", "משום", "דלחומרא"]) ∧
    (needed5045 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 5 = ["אבל", "הכא", "אימא", "לא", "צריכא:"]) ∧
    (needed5045 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FieldStringency
